/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Databases.Dependency.Functional
public import Mathlib.Order.Closure

/-!
# Attribute closure under functional dependencies

The fixpoint algorithm computes the closure `X⁺` of a set of attributes `X` under a finite set `Γ`
of functional dependencies: starting from `X`, it adds the right side of every dependency whose left
side is already present, until nothing changes. `FunctionalDependency.attributeClosure Γ` runs
`Γ.card` such rounds, which is enough, since a round that adds an attribute completes the right side
of a further dependency. It is a `ClosureOperator` whose closed sets are those that no dependency of
`Γ` can enlarge.

`Y ⊆ X⁺` holds exactly when Armstrong's axioms derive `X → Y` from `Γ`, so derivability is
decidable. Over columns with at least two values this is also implication over finite tables.
Without that assumption the closure can miss implied attributes, for example when a column has a
single value. No running time is claimed.

The statements are this library's own formulation. The text below was not consulted, so no statement
is presented as a particular numbered theorem of it.

## Main definitions

* `FunctionalDependency.attributeClosure`: the closure operator computed by the algorithm.

## Main results

* `FunctionalDependency.implies_iff_subset_attributeClosure`: over columns with at least two values,
  the closure contains exactly the implied attributes.
* `FunctionalDependency.subset_attributeClosure_iff_derivable`: the closure and Armstrong's axioms
  agree over every attribute type.

## References

* [S. Abiteboul, R. Hull, V. Vianu, *Foundations of Databases*][AbiteboulHullVianu1995]
-/

public section

namespace Cslib.Database.FunctionalDependency

variable {ι : Type*} [DecidableEq ι]

/-- One round of the algorithm: add the right side of every dependency whose left side is in `X`. -/
private def closureStep (Γ : Finset (FunctionalDependency ι)) (X : Finset ι) : Finset ι :=
  X ∪ (Γ.filter (·.lhs ⊆ X)).biUnion (·.rhs)

private theorem subset_closureStep (Γ : Finset (FunctionalDependency ι)) (X : Finset ι) :
    X ⊆ closureStep Γ X :=
  Finset.subset_union_left

private theorem rhs_subset_closureStep {Γ : Finset (FunctionalDependency ι)} {X : Finset ι}
    {f : FunctionalDependency ι} (hf : f ∈ Γ) (hX : f.lhs ⊆ X) : f.rhs ⊆ closureStep Γ X :=
  (Finset.subset_biUnion_of_mem (·.rhs) (Finset.mem_filter.2 ⟨hf, hX⟩)).trans
    Finset.subset_union_right

/-- A round stays inside any set that is closed under `Γ` and contains its input. -/
private theorem closureStep_subset {Γ : Finset (FunctionalDependency ι)} {X Z : Finset ι}
    (hZ : ∀ f ∈ Γ, f.lhs ⊆ Z → f.rhs ⊆ Z) (hX : X ⊆ Z) : closureStep Γ X ⊆ Z :=
  Finset.union_subset hX <| Finset.biUnion_subset.2 fun f hf =>
    hZ f (Finset.mem_filter.1 hf).1 ((Finset.mem_filter.1 hf).2.trans hX)

/-- Before the set stops changing, each round completes the right side of a further dependency. -/
private theorem closureStep_fixed_or_le_card (Γ : Finset (FunctionalDependency ι)) (X : Finset ι)
    (n : ℕ) :
    closureStep Γ ((closureStep Γ)^[n] X) = (closureStep Γ)^[n] X ∨
      n ≤ (Γ.filter (·.rhs ⊆ (closureStep Γ)^[n] X)).card := by
  induction n with
  | zero => exact .inr (Nat.zero_le _)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set C := (closureStep Γ)^[n] X
    by_cases hC : closureStep Γ C = C
    · exact .inl (by rw [hC, hC])
    obtain ⟨f, hf, hlhs, hrhs⟩ : ∃ f ∈ Γ, f.lhs ⊆ C ∧ ¬ f.rhs ⊆ C := by
      by_contra! h
      exact hC ((closureStep_subset h subset_rfl).antisymm (subset_closureStep Γ C))
    refine .inr ((ih.resolve_left hC).trans_lt (Finset.card_lt_card ?_))
    refine (Finset.ssubset_iff_of_subset fun g hg => ?_).2
      ⟨f, Finset.mem_filter.2 ⟨hf, rhs_subset_closureStep hf hlhs⟩,
        fun h => hrhs (Finset.mem_filter.1 h).2⟩
    obtain ⟨hgΓ, hgC⟩ := Finset.mem_filter.1 hg
    exact Finset.mem_filter.2 ⟨hgΓ, hgC.trans (subset_closureStep Γ C)⟩

/-- After `Γ.card` rounds the set is closed under `Γ`. -/
private theorem closed_iterate_closureStep (Γ : Finset (FunctionalDependency ι)) (X : Finset ι) :
    ∀ f ∈ Γ, f.lhs ⊆ (closureStep Γ)^[Γ.card] X → f.rhs ⊆ (closureStep Γ)^[Γ.card] X := by
  intro f hf hlhs
  rcases closureStep_fixed_or_le_card Γ X Γ.card with h | h
  · exact h ▸ rhs_subset_closureStep hf hlhs
  · have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Γ) h
    exact Finset.filter_eq_self.1 hall f hf

/-- The attribute closure `X⁺` of `X` under `Γ`, computed by `Γ.card` rounds of adding the right
side of every dependency whose left side is present. -/
def attributeClosure (Γ : Finset (FunctionalDependency ι)) : ClosureOperator (Finset ι) :=
  .ofPred (fun X => (closureStep Γ)^[Γ.card] X) (fun Z => ∀ f ∈ Γ, f.lhs ⊆ Z → f.rhs ⊆ Z)
    (fun X => Function.Iterate.rec (X ⊆ ·) subset_rfl
      (fun C h => h.trans (subset_closureStep Γ C)) Γ.card)
    (closed_iterate_closureStep Γ)
    fun _ Z hX hZ =>
      Function.Iterate.rec (· ⊆ Z) hX (fun _ h => closureStep_subset hZ h) Γ.card

/-- A set is closed when no dependency of `Γ` can enlarge it. -/
theorem isClosed_attributeClosure_iff {Γ : Finset (FunctionalDependency ι)} {X : Finset ι} :
    (attributeClosure Γ).IsClosed X ↔ ∀ f ∈ Γ, f.lhs ⊆ X → f.rhs ⊆ X :=
  Iff.rfl

/-- Derivable dependencies preserve every set that is closed under `Γ`. -/
private theorem rhs_subset_of_derivable {Γ : Set (FunctionalDependency ι)}
    {f : FunctionalDependency ι} {Z : Finset ι} (h : Derivable Γ f)
    (hZ : ∀ g ∈ Γ, g.lhs ⊆ Z → g.rhs ⊆ Z) (hf : f.lhs ⊆ Z) : f.rhs ⊆ Z := by
  induction h with
  | of_mem h => exact hZ _ h hf
  | reflexivity h => exact h.trans hf
  | augmentation W _ ih =>
    exact Finset.union_subset (ih (Finset.subset_union_left.trans hf))
      (Finset.subset_union_right.trans hf)
  | transitivity _ _ ih₁ ih₂ => exact ih₂ (ih₁ hf)

/-- The closure of `X` contains `Y` exactly when Armstrong's axioms derive `X → Y` from `Γ`. -/
theorem subset_attributeClosure_iff_derivable {Γ : Finset (FunctionalDependency ι)}
    {X Y : Finset ι} :
    Y ⊆ attributeClosure Γ X ↔ Derivable (Γ : Set (FunctionalDependency ι)) ⟨X, Y⟩ := by
  refine ⟨fun hY => ?_, fun h => ?_⟩
  · suffices Derivable (Γ : Set (FunctionalDependency ι)) ⟨X, attributeClosure Γ X⟩ from
      this.transitivity (.reflexivity hY)
    refine Function.Iterate.rec (fun C => Derivable (Γ : Set (FunctionalDependency ι)) ⟨X, C⟩)
      (.reflexivity subset_rfl) (fun C hC => derivable_of_forall_singleton fun a ha => ?_) Γ.card
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hC.transitivity (.reflexivity (Finset.singleton_subset_iff.2 ha))
    · obtain ⟨f, hf, haf⟩ := Finset.mem_biUnion.1 ha
      obtain ⟨hfΓ, hfC⟩ := Finset.mem_filter.1 hf
      exact ((hC.transitivity (.reflexivity hfC)).transitivity (.of_mem hfΓ)).transitivity
        (.reflexivity (Finset.singleton_subset_iff.2 haf))
  · exact rhs_subset_of_derivable h
      (isClosed_attributeClosure_iff.1 ((attributeClosure Γ).isClosed_closure X))
      ((attributeClosure Γ).le_closure X)

/-- Derivability from a finite set of dependencies is decided by the attribute closure. -/
instance decidableDerivable (Γ : Finset (FunctionalDependency ι)) (f : FunctionalDependency ι) :
    Decidable (Derivable (Γ : Set (FunctionalDependency ι)) f) :=
  decidable_of_iff _ subset_attributeClosure_iff_derivable

/-- **The attribute closure contains exactly the implied attributes**: over columns with at least
two values, `Γ` implies `X → Y` over finite tables exactly when `Y` lies in the closure of `X`. -/
theorem implies_iff_subset_attributeClosure {Attr : Type*} [DecidableEq Attr] {D : Attr → Type*}
    {S : Finset Attr} [∀ a : S, Nontrivial (D a)] {Γ : Finset (FunctionalDependency S)}
    {f : FunctionalDependency S} :
    Implies D (Γ : Set (FunctionalDependency S)) f ↔ f.rhs ⊆ attributeClosure Γ f.lhs :=
  implies_iff_derivable.trans subset_attributeClosure_iff_derivable.symm

/- Witnesses over attributes `0`, `1` and `2`, read as a person, the item they like and the kind of
that item. -/

-- Two rounds are needed: `person → item` fires first, then `item → kind`.
private example :
    attributeClosure ({⟨{1}, {2}⟩, ⟨{0}, {1}⟩} : Finset (FunctionalDependency ℕ)) {0} =
      {0, 1, 2} := by
  decide

-- An empty left side fires from `item` and from the empty set. No dependencies add nothing.
private example :
    let Γ : Finset (FunctionalDependency ℕ) := {⟨{0}, {1}⟩, ⟨∅, {2}⟩}
    attributeClosure Γ {1} = {1, 2} ∧ attributeClosure Γ ∅ = {2} ∧
      attributeClosure (∅ : Finset (FunctionalDependency ℕ)) {0} = {0} := by
  decide

-- Derivability is decided: `person → kind` follows by transitivity and `kind → person` does not.
private example :
    let Γ : Finset (FunctionalDependency ℕ) := {⟨{0}, {1}⟩, ⟨{1}, {2}⟩}
    Derivable (Γ : Set (FunctionalDependency ℕ)) ⟨{0}, {2}⟩ ∧
      ¬ Derivable (Γ : Set (FunctionalDependency ℕ)) ⟨{2}, {0}⟩ := by
  decide

-- On a schema, implication over `Bool` columns is read off the closure.
private example :
    let S : Finset ℕ := {0, 1, 2}
    let person : S := ⟨0, by decide⟩
    let item : S := ⟨1, by decide⟩
    let kind : S := ⟨2, by decide⟩
    let Γ : Finset (FunctionalDependency S) := {⟨{person}, {item}⟩, ⟨{item}, {kind}⟩}
    Implies (fun _ => Bool) (Γ : Set (FunctionalDependency S)) ⟨{person}, {kind}⟩ ∧
      ¬ Implies (fun _ => Bool) (Γ : Set (FunctionalDependency S)) ⟨{kind}, {person}⟩ := by
  intro S person item kind Γ
  exact ⟨implies_iff_subset_attributeClosure.2 (by decide),
    implies_iff_subset_attributeClosure.not.2 (by decide)⟩

-- With a one-valued column `∅ → a` is implied although `a` is not in the closure of `∅`.
private example :
    let a : ({0} : Finset ℕ) := ⟨0, by decide⟩
    let Γ : Finset (FunctionalDependency ({0} : Finset ℕ)) := ∅
    Implies (fun _ => Unit) (Γ : Set (FunctionalDependency ({0} : Finset ℕ))) ⟨∅, {a}⟩ ∧
      ¬ {a} ⊆ attributeClosure Γ ∅ :=
  ⟨fun _ _ _ _ _ _ _ _ _ => Subsingleton.elim (α := Unit) _ _, by decide⟩

end Cslib.Database.FunctionalDependency
