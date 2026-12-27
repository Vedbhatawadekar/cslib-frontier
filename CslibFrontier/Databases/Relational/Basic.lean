/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Pi

/-!
# Finite relations on typed schemas

A schema is a finite set of attributes, each with its own value type. Tables contain finitely
many rows without requiring finite value domains. Natural join combines compatible rows;
semijoin retains left rows with a matching right row. `join_semijoin_left` proves that this
reduction preserves the natural join.

The operations use set semantics: duplicate rows carry no multiplicity.

Natural join is commutative and associative and has a unit. The schemas `S ∪ T` and `T ∪ S` are
equal but tables over them have different types, so these laws reindex the columns with `project`
along the equality. `project_project` and `project_self` compose and remove such reindexings.

Selection is `Finset.filter`, and union and difference are `∪` and `\`. Several of their laws are
Mathlib's, so they have no copy here: `Finset.filter_union` (selection distributes over union),
`Finset.filter_image` (selection commutes with projection) and `Finset.image_union` (projection
distributes over union). Use the last two with `exact`, not `rw`, which does not see through
`project`. Projection does not distribute over difference.

## Main definitions

* `Row` and `Table`: typed rows and finite tables.
* `Compatible`: agreement on shared attributes.
* `project`, `join` and `semijoin`: finite relational operations.

## Main results

* `mem_join`: restriction-based semantics of natural join.
* `semijoin_eq_project_join`: semijoin is the projection of the natural join to the left schema.
* `join_semijoin_left`, `join_semijoin_right`: semijoin reduction preserves natural join.
* `union_join`, `join_union`, `sdiff_join`, `join_sdiff`: natural join distributes over union
  and difference in each argument.
* `filter_join_left`, `filter_join_right`: a selection on the columns of one argument of a join
  can be applied to that argument first.
* `join_comm`, `join_assoc`: natural join is commutative and associative.
* `join_unit`, `unit_join`: a nonempty table over the empty schema is a unit for natural join.
* `project_join`: a join can be projected input by input, if the shared attributes are kept.
-/

public section

namespace Cslib.Database

variable {Attr : Type*} {D : Attr → Type*}

/-- A row assigns a value of the appropriate type to each attribute in its schema. -/
abbrev Row (D : Attr → Type*) (S : Finset Attr) := (a : S) → D a

/-- A finite table with set semantics over a typed schema. -/
abbrev Table (D : Attr → Type*) (S : Finset Attr) := Finset (Row D S)

variable [DecidableEq Attr] {S T : Finset Attr}

/-- Two rows agree wherever their schemas overlap. -/
@[expose] def Compatible (r : Row D S) (q : Row D T) : Prop :=
  ∀ (a : Attr) (hs : a ∈ S) (ht : a ∈ T), r ⟨a, hs⟩ = q ⟨a, ht⟩

omit [DecidableEq Attr] in
/-- Agreement of rows is symmetric. -/
theorem Compatible.symm {r : Row D S} {q : Row D T} (h : Compatible r q) :
    Compatible q r := fun a ht hs => (h a hs ht).symm

/-- Combine two rows, choosing the left value on their common attributes. -/
@[expose] def combine (r : Row D S) (q : Row D T) : Row D (S ∪ T) :=
  fun a => if h : a.val ∈ S then r ⟨a.val, h⟩
    else q ⟨a.val, (Finset.mem_union.mp a.property).resolve_left h⟩

/-- Restricting a combined row to its left schema recovers its left input. -/
@[simp] theorem restrict_combine_left (r : Row D S) (q : Row D T) :
    Finset.restrict₂ Finset.subset_union_left (combine r q) = r := by
  funext a
  simp [combine, a.property]

/-- Compatible rows are also recovered on the right schema. -/
theorem restrict_combine_right {r : Row D S} {q : Row D T} (h : Compatible r q) :
    Finset.restrict₂ Finset.subset_union_right (combine r q) = q := by
  funext a
  by_cases hs : a.val ∈ S
  · simpa [combine, hs] using h a.val hs a.property
  · simp [combine, hs]

/-- Combining restrictions of a row recovers the row. -/
@[simp] theorem combine_restrict (t : Row D (S ∪ T)) :
    combine (Finset.restrict₂ Finset.subset_union_left t)
      (Finset.restrict₂ Finset.subset_union_right t) = t := by
  funext a
  by_cases hs : a.val ∈ S <;> simp [combine, hs]

omit [DecidableEq Attr] in
/-- Restrictions of a row to two schemas agree on their common attributes. -/
theorem compatible_restrict {V : Finset Attr} (hS : S ⊆ V) (hT : T ⊆ V) (t : Row D V) :
    Compatible (Finset.restrict₂ hS t) (Finset.restrict₂ hT t) :=
  fun _ _ _ => rfl

variable [∀ a, DecidableEq (D a)]

instance decidableCompatible (r : Row D S) (q : Row D T) : Decidable (Compatible r q) :=
  inferInstanceAs (Decidable (∀ (a : Attr) (hs : a ∈ S) (ht : a ∈ T),
    r ⟨a, hs⟩ = q ⟨a, ht⟩))

/-- Project a finite table onto a subset of its attributes, removing duplicate rows. -/
@[expose] def project (h : S ⊆ T) (R : Table D T) : Table D S :=
  R.image (Finset.restrict₂ h)

omit [DecidableEq Attr] in
/-- A projected row is the restriction of an input row. -/
@[simp] theorem mem_project {h : S ⊆ T} {R : Table D T} {r : Row D S} :
    r ∈ project h R ↔ ∃ t ∈ R, Finset.restrict₂ h t = r := Finset.mem_image

omit [DecidableEq Attr] in
/-- Projecting a table onto its whole schema changes nothing. -/
@[simp] theorem project_self (R : Table D S) : project (Finset.Subset.refl S) R = R :=
  Finset.image_id

omit [DecidableEq Attr] in
/-- Successive projections compose. -/
@[simp] theorem project_project {V : Finset Attr} (h : S ⊆ T) (h' : T ⊆ V) (R : Table D V) :
    project h (project h' R) = project (h.trans h') R :=
  Finset.image_image

/-- Natural join enumerates compatible pairs and combines their rows. -/
@[expose] def join (R : Table D S) (Q : Table D T) : Table D (S ∪ T) :=
  ((R ×ˢ Q).filter fun p : Row D S × Row D T => Compatible p.1 p.2).image
    fun p => combine p.1 p.2

/-- Semijoin retains exactly the left rows with a compatible right row. -/
@[expose] def semijoin (R : Table D S) (Q : Table D T) : Table D S :=
  R.filter fun r => ∃ q ∈ Q, Compatible r q

/-- Membership in a semijoin is existence of a matching right row. -/
@[simp] theorem mem_semijoin {R : Table D S} {Q : Table D T} {r : Row D S} :
    r ∈ semijoin R Q ↔ r ∈ R ∧ ∃ q ∈ Q, Compatible r q := by
  classical
  simp [semijoin]

/-- Natural join agrees with independently stated restriction-based semantics. -/
@[simp] theorem mem_join {R : Table D S} {Q : Table D T} {t : Row D (S ∪ T)} :
    t ∈ join R Q ↔
      Finset.restrict₂ Finset.subset_union_left t ∈ R ∧
      Finset.restrict₂ Finset.subset_union_right t ∈ Q := by
  classical
  simp only [join, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨r, q⟩, ⟨⟨hr, hq⟩, hc⟩, rfl⟩
    simpa [restrict_combine_right hc] using And.intro hr hq
  · rintro ⟨hr, hq⟩
    exact ⟨(_, _), ⟨⟨hr, hq⟩, compatible_restrict Finset.subset_union_left
      Finset.subset_union_right t⟩, combine_restrict t⟩

/-- Semijoin only removes rows. -/
theorem semijoin_subset (R : Table D S) (Q : Table D T) : semijoin R Q ⊆ R := by
  intro r hr
  exact (mem_semijoin.mp hr).1

/-- No left row can match an empty right table. -/
@[simp] theorem semijoin_empty (R : Table D S) :
    semijoin R (∅ : Table D T) = ∅ := by
  ext r
  simp

/-- Filtering an empty left table leaves it empty. -/
@[simp] theorem empty_semijoin (Q : Table D T) :
    semijoin (∅ : Table D S) Q = ∅ := by
  ext r
  simp

/-- Reducing the left relation by semijoin preserves the natural join. -/
theorem join_semijoin_left (R : Table D S) (Q : Table D T) :
    join (semijoin R Q) Q = join R Q := by
  ext t
  simp only [mem_join, mem_semijoin]
  constructor
  · rintro ⟨⟨hr, _⟩, hq⟩
    exact ⟨hr, hq⟩
  · rintro ⟨hr, hq⟩
    exact ⟨⟨hr, _, hq,
      compatible_restrict Finset.subset_union_left Finset.subset_union_right t⟩, hq⟩

/-- Reducing the right relation by semijoin preserves the natural join. -/
theorem join_semijoin_right (R : Table D S) (Q : Table D T) :
    join R (semijoin Q R) = join R Q := by
  ext t
  simp only [mem_join, mem_semijoin]
  constructor
  · rintro ⟨hr, hq, _⟩
    exact ⟨hr, hq⟩
  · rintro ⟨hr, hq⟩
    exact ⟨hr, hq, _, hr,
      compatible_restrict Finset.subset_union_right Finset.subset_union_left t⟩

/-- Semijoin is the projection of the natural join to the left schema. -/
theorem semijoin_eq_project_join (R : Table D S) (Q : Table D T) :
    semijoin R Q = project Finset.subset_union_left (join R Q) := by
  ext r
  simp only [mem_semijoin, mem_project, mem_join]
  constructor
  · rintro ⟨hr, q, hq, hc⟩
    exact ⟨combine r q, ⟨by rwa [restrict_combine_left], by rwa [restrict_combine_right hc]⟩,
      restrict_combine_left r q⟩
  · rintro ⟨t, ⟨hr, hq⟩, rfl⟩
    exact ⟨hr, _, hq, compatible_restrict Finset.subset_union_left Finset.subset_union_right t⟩

/-! ### Union, difference, selection and monotonicity -/

/-- Natural join distributes over a union of left tables. -/
theorem union_join (R R' : Table D S) (Q : Table D T) :
    join (R ∪ R') Q = join R Q ∪ join R' Q := by
  ext t
  simp only [mem_join, Finset.mem_union, or_and_right]

/-- Natural join distributes over a union of right tables. -/
theorem join_union (R : Table D S) (Q Q' : Table D T) :
    join R (Q ∪ Q') = join R Q ∪ join R Q' := by
  ext t
  simp only [mem_join, Finset.mem_union, and_or_left]

/-- Natural join distributes over a difference of left tables. -/
theorem sdiff_join (R R' : Table D S) (Q : Table D T) :
    join (R \ R') Q = join R Q \ join R' Q := by
  ext t
  simp only [mem_join, Finset.mem_sdiff]
  grind

/-- Natural join distributes over a difference of right tables. -/
theorem join_sdiff (R : Table D S) (Q Q' : Table D T) :
    join R (Q \ Q') = join R Q \ join R Q' := by
  ext t
  simp only [mem_join, Finset.mem_sdiff]
  grind

/-- A selection on the columns of the left table can be applied before joining. -/
theorem filter_join_left (R : Table D S) (Q : Table D T) (p : Row D S → Prop) [DecidablePred p] :
    (join R Q).filter (fun t => p (Finset.restrict₂ Finset.subset_union_left t)) =
      join (R.filter p) Q := by
  ext t
  simp only [Finset.mem_filter, mem_join]
  exact and_right_comm

/-- A selection on the columns of the right table can be applied before joining. -/
theorem filter_join_right (R : Table D S) (Q : Table D T) (p : Row D T → Prop) [DecidablePred p] :
    (join R Q).filter (fun t => p (Finset.restrict₂ Finset.subset_union_right t)) =
      join R (Q.filter p) := by
  ext t
  simp only [Finset.mem_filter, mem_join]
  exact and_assoc

/-- Natural join is monotone in both tables. -/
@[gcongr] theorem join_subset_join {R R' : Table D S} {Q Q' : Table D T} (hR : R ⊆ R')
    (hQ : Q ⊆ Q') : join R Q ⊆ join R' Q' := fun _ ht =>
  mem_join.mpr ⟨hR (mem_join.mp ht).1, hQ (mem_join.mp ht).2⟩

omit [DecidableEq Attr] in
/-- Projection is monotone. -/
@[gcongr] theorem project_subset_project (h : S ⊆ T) {R R' : Table D T} (hR : R ⊆ R') :
    project h R ⊆ project h R' :=
  Finset.image_subset_image hR

/-! ### Commutativity, associativity, units and projection

The schemas `S ∪ T` and `T ∪ S` are equal, but tables over them have different types. Projection
along an inclusion between equal schemas only reindexes the columns, so the laws below use it in
place of type casts. -/

/-- Joining an empty left table gives the empty table. -/
@[simp] theorem empty_join (Q : Table D T) : join (∅ : Table D S) Q = ∅ := by
  ext t
  simp

/-- Joining an empty right table gives the empty table. -/
@[simp] theorem join_empty (R : Table D S) : join R (∅ : Table D T) = ∅ := by
  ext t
  simp

/-- Natural join is commutative, up to reindexing along `S ∪ T = T ∪ S`. -/
theorem join_comm (R : Table D S) (Q : Table D T) :
    join R Q = project (Finset.union_comm S T).subset (join Q R) := by
  ext t
  rw [mem_join, mem_project]
  constructor
  · rintro ⟨hr, hq⟩
    exact ⟨Finset.restrict₂ (Finset.union_comm T S).subset t, mem_join.mpr ⟨hq, hr⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact (mem_join.mp hu).symm

/-- Natural join is associative, up to reindexing along the associativity of schema union. -/
theorem join_assoc {V : Finset Attr} (R : Table D S) (Q : Table D T) (U : Table D V) :
    join (join R Q) U = project (Finset.union_assoc S T V).subset (join R (join Q U)) := by
  ext t
  rw [mem_project]
  constructor
  · intro ht
    refine ⟨Finset.restrict₂ (Finset.union_assoc S T V).symm.subset t, ?_, rfl⟩
    simp only [mem_join] at ht ⊢
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  · rintro ⟨u, hu, rfl⟩
    simp only [mem_join] at hu ⊢
    exact ⟨⟨hu.1, hu.2.1⟩, hu.2.2⟩

/-- A nonempty table over the empty schema is a unit for natural join on the right. -/
theorem join_unit (R : Table D S) {E : Table D ∅} (hE : E.Nonempty) :
    join R E = project (Finset.union_empty S).subset R := by
  obtain ⟨e, he⟩ := hE
  ext t
  rw [mem_join, mem_project]
  constructor
  · rintro ⟨hr, _⟩
    exact ⟨_, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨hr, by rwa [Subsingleton.elim (Finset.restrict₂ _ _) e]⟩

/-- A nonempty table over the empty schema is a unit for natural join on the left. -/
theorem unit_join (R : Table D S) {E : Table D ∅} (hE : E.Nonempty) :
    join E R = project (Finset.empty_union S).subset R := by
  rw [join_comm, join_unit R hE, project_project]

/-- Projecting a join onto `A ∪ B` is joining the projections onto `A` and `B`, provided that `A`
and `B` both keep every shared attribute. -/
theorem project_join {A B : Finset Attr} (hA : A ⊆ S) (hB : B ⊆ T) (h : S ∩ T ⊆ A ∩ B)
    (R : Table D S) (Q : Table D T) :
    project (Finset.union_subset_union hA hB) (join R Q) = join (project hA R) (project hB Q) := by
  ext t
  simp only [mem_project, mem_join]
  constructor
  · rintro ⟨u, ⟨hr, hq⟩, rfl⟩
    exact ⟨⟨_, hr, rfl⟩, _, hq, rfl⟩
  · rintro ⟨⟨r, hr, hrt⟩, q, hq, hqt⟩
    have hc : Compatible r q := fun a ha hb => by
      obtain ⟨haA, haB⟩ := Finset.mem_inter.mp (h (Finset.mem_inter.mpr ⟨ha, hb⟩))
      exact (congrFun hrt ⟨a, haA⟩).trans (congrFun hqt ⟨a, haB⟩).symm
    refine ⟨combine r q, ⟨by rwa [restrict_combine_left], by rwa [restrict_combine_right hc]⟩, ?_⟩
    funext ⟨a, ha⟩
    rcases Finset.mem_union.mp ha with haA | haB
    · exact (congrFun (restrict_combine_left r q) ⟨a, hA haA⟩).trans (congrFun hrt ⟨a, haA⟩)
    · exact (congrFun (restrict_combine_right hc) ⟨a, hB haB⟩).trans (congrFun hqt ⟨a, haB⟩)

end Cslib.Database
