/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Databases.Relational.Basic

/-!
# Functional dependencies and Armstrong's axioms

A functional dependency `X → Y` on a schema requires that rows which agree on every attribute in
`X` also agree on every attribute in `Y`. `X` and `Y` are sets of attributes of the schema itself,
so a dependency cannot mention an attribute that the schema lacks.

`FunctionalDependency.Implies D Γ f` says that every finite table with column types `D` that
satisfies all dependencies in `Γ` also satisfies `f`. `FunctionalDependency.Derivable Γ f` says that
Armstrong's axioms of reflexivity, augmentation and transitivity derive `f` from `Γ`. Derivable
dependencies are implied over every choice of column types. Conversely, when every column of the
schema has at least two values, implied dependencies are derivable. The proof takes two rows that
agree exactly on the attributes `a` for which `X → a` is derivable, where `X` is the left side of
`f`. The assumption on the columns is needed: if column `a` has at most one value, then `∅ → a`
holds in every table, although the axioms do not derive it from the empty set of dependencies.

The statements are this library's own formulation. The texts below were not consulted, so no
statement is presented as a particular numbered theorem of theirs.

## Main definitions

* `FunctionalDependency`: the two attribute sets `lhs` and `rhs` of a dependency.
* `FunctionalDependency.HoldsIn`: satisfaction of a dependency by a finite table.
* `FunctionalDependency.Implies`: implication over finite tables with given column types.
* `FunctionalDependency.Derivable`: derivability by Armstrong's axioms.

## Main results

* `FunctionalDependency.Derivable.implies`: Armstrong's axioms are sound.
* `FunctionalDependency.implies_iff_derivable`: Armstrong's axioms are sound and complete over
  columns with at least two values.
* `FunctionalDependency.derivable_of_forall_singleton`: the union rule.

## References

* [S. Abiteboul, R. Hull, V. Vianu, *Foundations of Databases*][AbiteboulHullVianu1995]
* [W. W. Armstrong, *Dependency Structures of Data Base Relationships*][Armstrong1974]
-/

public section

namespace Cslib.Database

variable {Attr : Type*} {D : Attr → Type*} {S : Finset Attr}

/-- A functional dependency `lhs → rhs` over the attributes `ι`. A dependency on a schema `S` takes
`ι` to be `S`. -/
structure FunctionalDependency (ι : Type*) where
  /-- The attributes on which rows have to agree. -/
  lhs : Finset ι
  /-- The attributes on which such rows then agree. -/
  rhs : Finset ι
  deriving @[expose] DecidableEq

namespace FunctionalDependency

/-- The dependency holds in a table when rows that agree on `lhs` also agree on `rhs`. -/
@[expose] def HoldsIn (f : FunctionalDependency S) (R : Table D S) : Prop :=
  ∀ r ∈ R, ∀ q ∈ R, (∀ a ∈ f.lhs, r a = q a) → ∀ a ∈ f.rhs, r a = q a

instance decidableHoldsIn [∀ a : S, DecidableEq (D a)] (f : FunctionalDependency S)
    (R : Table D S) :
    Decidable (f.HoldsIn R) :=
  inferInstanceAs (Decidable
    (∀ r ∈ R, ∀ q ∈ R, (∀ a ∈ f.lhs, r a = q a) → ∀ a ∈ f.rhs, r a = q a))

/-- `Γ` implies `f` over the column types `D` when every finite table satisfying all dependencies
in `Γ` also satisfies `f`. -/
@[expose] def Implies (D : Attr → Type*) (Γ : Set (FunctionalDependency S))
    (f : FunctionalDependency S) : Prop :=
  ∀ R : Table D S, (∀ g ∈ Γ, g.HoldsIn R) → f.HoldsIn R

/-- Derivability of a functional dependency from `Γ` by Armstrong's axioms. -/
inductive Derivable {ι : Type*} [DecidableEq ι] (Γ : Set (FunctionalDependency ι)) :
    FunctionalDependency ι → Prop
  /-- Every member of `Γ` is derivable. -/
  | of_mem {f : FunctionalDependency ι} (h : f ∈ Γ) : Derivable Γ f
  /-- Reflexivity: `X → Y` is derivable when `Y ⊆ X`. -/
  | reflexivity {X Y : Finset ι} (h : Y ⊆ X) : Derivable Γ ⟨X, Y⟩
  /-- Augmentation: from `X → Y` derive `X ∪ Z → Y ∪ Z`. -/
  | augmentation {X Y : Finset ι} (Z : Finset ι) (h : Derivable Γ ⟨X, Y⟩) :
      Derivable Γ ⟨X ∪ Z, Y ∪ Z⟩
  /-- Transitivity: from `X → Y` and `Y → Z` derive `X → Z`. -/
  | transitivity {X Y Z : Finset ι} (h₁ : Derivable Γ ⟨X, Y⟩) (h₂ : Derivable Γ ⟨Y, Z⟩) :
      Derivable Γ ⟨X, Z⟩

/-- The union rule: attributes derived from `X` one at a time are derived from `X` together. -/
theorem derivable_of_forall_singleton {ι : Type*} [DecidableEq ι]
    {Γ : Set (FunctionalDependency ι)} {X Y : Finset ι} (h : ∀ a ∈ Y, Derivable Γ ⟨X, {a}⟩) :
    Derivable Γ ⟨X, Y⟩ := by
  induction Y using Finset.induction with
  | empty => exact .reflexivity (Finset.empty_subset X)
  | insert a Y _ ih =>
    have ha : Derivable Γ ⟨X, X ∪ {a}⟩ := by
      have := (h a (Finset.mem_insert_self a Y)).augmentation X
      rwa [Finset.union_self, Finset.union_comm] at this
    have hY : Derivable Γ ⟨X ∪ {a}, Y ∪ {a}⟩ :=
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)).augmentation {a}
    rw [Finset.insert_eq, Finset.union_comm]
    exact ha.transitivity hY

/-- **Soundness** of Armstrong's axioms, over every choice of column types. -/
theorem Derivable.implies [DecidableEq Attr] {Γ : Set (FunctionalDependency S)}
    {f : FunctionalDependency S} (h : Derivable Γ f) : Implies D Γ f := by
  intro R hR
  induction h with
  | of_mem hf => exact hR _ hf
  | reflexivity hYX => exact fun r _ q _ heq a ha => heq a (hYX ha)
  | augmentation Z _ ih =>
    intro r hr q hq heq a ha
    rcases Finset.mem_union.1 ha with ha | ha
    · exact ih r hr q hq (fun b hb => heq b (Finset.mem_union_left _ hb)) a ha
    · exact heq a (Finset.mem_union_right _ ha)
  | transitivity _ _ ih₁ ih₂ => exact fun r hr q hq heq => ih₂ r hr q hq (ih₁ r hr q hq heq)

/-- The completeness half of `implies_iff_derivable`. -/
private theorem derivable_of_implies [DecidableEq Attr] [∀ a : S, Nontrivial (D a)]
    {Γ : Set (FunctionalDependency S)} {f : FunctionalDependency S} (h : Implies D Γ f) :
    Derivable Γ f := by
  classical
  -- Two rows `u` and `q` that agree exactly on the attributes determined by `f.lhs`.
  choose u v huv using fun a : S => exists_pair_ne (D a)
  let q : Row D S := fun a => if Derivable Γ ⟨f.lhs, {a}⟩ then u a else v a
  have agree (a : S) : u a = q a ↔ Derivable Γ ⟨f.lhs, {a}⟩ := by
    by_cases ha : Derivable Γ ⟨f.lhs, {a}⟩ <;> simp [q, ha, huv a]
  have closed (X : Finset S) (hX : ∀ a ∈ X, u a = q a) : Derivable Γ ⟨f.lhs, X⟩ :=
    derivable_of_forall_singleton fun a ha => (agree a).1 (hX a ha)
  -- The table `{u, q}` satisfies every dependency in `Γ`, hence also `f`.
  have model : ∀ g ∈ Γ, g.HoldsIn ({u, q} : Table D S) := by
    intro g hg
    have key (heq : ∀ a ∈ g.lhs, u a = q a) : ∀ a ∈ g.rhs, u a = q a := fun a ha =>
      (agree a).2 (((closed _ heq).transitivity (.of_mem hg)).transitivity
        (.reflexivity (Finset.singleton_subset_iff.2 ha)))
    simp only [HoldsIn, Finset.mem_insert, Finset.mem_singleton]
    rintro r (rfl | rfl) r' (rfl | rfl) heq a ha
    · rfl
    · exact key heq a ha
    · exact (key (fun b hb => (heq b hb).symm) a ha).symm
    · rfl
  exact closed f.rhs fun a ha => h _ model u (by simp) q (by simp)
    (fun b hb => (agree b).2 (.reflexivity (Finset.singleton_subset_iff.2 hb))) a ha

/-- **Armstrong's axioms are sound and complete**: over columns with at least two values, `Γ`
implies `f` over finite tables exactly when the axioms derive `f` from `Γ`. -/
theorem implies_iff_derivable [DecidableEq Attr] [∀ a : S, Nontrivial (D a)]
    {Γ : Set (FunctionalDependency S)} {f : FunctionalDependency S} :
    Implies D Γ f ↔ Derivable Γ f :=
  ⟨derivable_of_implies, Derivable.implies⟩

/- Witnesses over columns `0`, `1` and `2`, read as a person, the item they like and the kind of
that item. -/

-- Two people who like the same item: `person → item` holds and `item → person` fails.
private example :
    let S : Finset ℕ := {0, 1}
    let person : S := ⟨0, by decide⟩
    let item : S := ⟨1, by decide⟩
    let R : Table (fun _ => ℕ) S := {fun _ => 0, fun a => if a.val = 0 then 1 else 0}
    (⟨{person}, {item}⟩ : FunctionalDependency S).HoldsIn R ∧
      ¬ (⟨{item}, {person}⟩ : FunctionalDependency S).HoldsIn R := by
  decide

-- Transitivity derives `person → kind`, and the converse `kind → person` is not derivable.
private example :
    let S : Finset ℕ := {0, 1, 2}
    let person : S := ⟨0, by decide⟩
    let item : S := ⟨1, by decide⟩
    let kind : S := ⟨2, by decide⟩
    let Γ : Set (FunctionalDependency S) := {⟨{person}, {item}⟩, ⟨{item}, {kind}⟩}
    Derivable Γ ⟨{person}, {kind}⟩ ∧ ¬ Derivable Γ ⟨{kind}, {person}⟩ := by
  intro S person item kind Γ
  refine ⟨.transitivity (Y := {item}) (.of_mem (Or.inl rfl)) (.of_mem (Or.inr rfl)), fun h => ?_⟩
  have model : ∀ g ∈ Γ, g.HoldsIn (D := fun _ => ℕ)
      {fun _ => 0, fun a => if a.val = 0 then 1 else 0} := by
    rintro g (rfl | rfl) <;> decide
  exact absurd (h.implies (D := fun _ => ℕ) _ model) (by decide)

-- With a one-valued column `∅ → a` holds in every table, yet the axioms do not derive it.
private example :
    let f : FunctionalDependency ({0} : Finset ℕ) := ⟨∅, {⟨0, by decide⟩}⟩
    Implies (fun _ => Unit) ∅ f ∧ ¬ Derivable ∅ f := by
  intro f
  refine ⟨fun _ _ _ _ _ _ _ _ _ => Subsingleton.elim (α := Unit) _ _, fun h => ?_⟩
  have := h.implies (D := fun _ => ℕ) {fun _ => 0, fun _ => 1} (by simp)
  exact absurd this (by decide)

end FunctionalDependency

end Cslib.Database
