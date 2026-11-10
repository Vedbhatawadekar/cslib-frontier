/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/

module
-- upstream: candidate

public import CslibFrontier.Databases.Relational.Basic

/-!
# Yannakakis reduction on rooted join trees

The `JoinTree` constructors describe a rooted tree by attaching a child subtree to the root
of a previously constructed tree. The separator hypothesis is running intersection: attributes
shared across the new edge occur in both endpoint bags. Repeated attachment permits any finite
number of children. Value domains need not be finite or inhabited.
-/

public section

namespace Cslib.Database

variable {Attr : Type*} [DecidableEq Attr] {D : Attr → Type*}

/-- A rooted join tree indexed by its root bag and the union of all its bags. -/
inductive JoinTree : Finset Attr → Finset Attr → Type _ where
  /-- A single relation occurrence. -/
  | leaf (S : Finset Attr) : JoinTree S S
  /-- Attach a child at the root; the separator condition is running intersection. -/
  | attach {R S T U : Finset Attr} (left : JoinTree R S) (right : JoinTree T U)
      (separator : S ∩ U ⊆ R ∩ T) : JoinTree R (S ∪ U)

namespace JoinTree

variable {R S T U : Finset Attr}

/-- The root bag is contained in the full schema. -/
theorem root_subset (p : JoinTree R S) : R ⊆ S := by
  induction p with
  | leaf => exact Finset.Subset.refl _
  | attach p q h ih _ => exact ih.trans Finset.subset_union_left

/-- One finite input table for each relation occurrence in a join tree. -/
@[expose] def Tables : {R S : Finset Attr} → JoinTree R S → Type _
  | _, _, .leaf S => Table D S
  | _, _, .attach p q _ => Tables p × Tables q

/-- The table at the root occurrence. -/
@[expose] def root : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables (D := D) → Table D R
  | _, _, .leaf _, d => d
  | _, _, .attach p _ _, d => p.root d.1

/-- Replace only the root occurrence's table. -/
@[expose] def replaceRoot : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables (D := D) → Table D R → p.Tables (D := D)
  | _, _, .leaf _, _, A => A
  | _, _, .attach p _ _, d, A => (p.replaceRoot d.1 A, d.2)

@[simp] theorem root_replaceRoot (p : JoinTree R S) (d : p.Tables (D := D)) (A : Table D R) :
    p.root (p.replaceRoot d A) = A := by
  induction p with
  | leaf => rfl
  | attach p q h ih _ => exact ih d.1 A

variable [∀ a, DecidableEq (D a)]

/-- Evaluate by joining the tables along the supplied tree. -/
@[expose] def evaluate : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables (D := D) → Table D S
  | _, _, .leaf _, d => d
  | _, _, .attach p q _, d => join (p.evaluate d.1) (q.evaluate d.2)

/-- Declarative semantics: restriction to every occurrence must belong to its input table. -/
@[expose] def Satisfies : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables (D := D) → Row D S → Prop
  | _, _, .leaf _, d, t => @Membership.mem (Row D _) (Table D _) inferInstance d t
  | _, _, .attach p q _, d, t =>
      p.Satisfies d.1 (Finset.restrict₂ Finset.subset_union_left t) ∧
      q.Satisfies d.2 (Finset.restrict₂ Finset.subset_union_right t)

/-- Tree-join evaluation agrees with declarative relational semantics. -/
@[simp] theorem mem_evaluate (p : JoinTree R S) (d : p.Tables (D := D)) (t : Row D S) :
    t ∈ p.evaluate d ↔ p.Satisfies d t := by
  induction p with
  | leaf => rfl
  | attach p q h ih iq => simp only [evaluate, Satisfies, mem_join, ih, iq]

/-- Every result restricts to a row of the root table. -/
theorem root_mem_of_mem_evaluate (p : JoinTree R S) (d : p.Tables (D := D))
    {t : Row D S} (ht : t ∈ p.evaluate d) :
    Finset.restrict₂ p.root_subset t ∈ p.root d := by
  induction p with
  | leaf => exact ht
  | attach p q h ih _ => exact ih d.1 (mem_join.mp ht).1

/-- Restricting a root table only adds the corresponding root membership constraint. -/
theorem mem_evaluate_replaceRoot (p : JoinTree R S) (d : p.Tables (D := D))
    (A : Table D R) (hA : A ⊆ p.root d) (t : Row D S) :
    t ∈ p.evaluate (p.replaceRoot d A) ↔
      t ∈ p.evaluate d ∧ Finset.restrict₂ p.root_subset t ∈ A := by
  induction p with
  | leaf => exact ⟨fun h => ⟨hA h, h⟩, fun h => h.2⟩
  | attach p q h ih _ =>
    simp only [evaluate, replaceRoot, mem_join, ih d.1 A hA]
    exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm

/-- The bottom-up pass: reduce the root against each already reduced child. -/
@[expose] def bottomUp : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables (D := D) → p.Tables (D := D)
  | _, _, .leaf _, d => d
  | _, _, .attach p q _, d =>
      let l := p.bottomUp d.1
      let r := q.bottomUp d.2
      (p.replaceRoot l (semijoin (p.root l) (q.root r)), r)

/-- The top-down pass with an externally selected subset of the root table.
Each child is reduced against its parent before descending into that child. -/
@[expose] def topDown : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables (D := D) → Table D R → p.Tables (D := D)
  | _, _, .leaf _, _, A => A
  | _, _, .attach p q _, d, A =>
      (p.topDown d.1 A, q.topDown d.2 (semijoin (q.root d.2) A))

@[simp] theorem root_topDown (p : JoinTree R S) (d : p.Tables (D := D)) (A : Table D R) :
    p.root (p.topDown d A) = A := by
  induction p with
  | leaf => rfl
  | attach p q h ih _ => exact ih d.1 A

/-- The two-pass semijoin reduction. -/
@[expose] def reduce (p : JoinTree R S) (d : p.Tables (D := D)) : p.Tables (D := D) :=
  let b := p.bottomUp d
  p.topDown b (p.root b)

/-- Every left row has a matching right row. -/
@[expose] def Supports (A : Table D R) (B : Table D T) : Prop :=
  ∀ r ∈ A, ∃ s ∈ B, Compatible r s

/-- Every parent row has support below each edge. -/
@[expose] def Upward : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables (D := D) → Prop
  | _, _, .leaf _, _ => True
  | _, _, .attach p q _, d =>
      p.Upward d.1 ∧ q.Upward d.2 ∧ Supports (p.root d.1) (q.root d.2)

/-- Both directions of each edge have support. -/
@[expose] def Consistent : {R S : Finset Attr} → (p : JoinTree R S) → p.Tables (D := D) → Prop
  | _, _, .leaf _, _ => True
  | _, _, .attach p q _, d =>
      p.Consistent d.1 ∧ q.Consistent d.2 ∧
      Supports (p.root d.1) (q.root d.2) ∧ Supports (q.root d.2) (p.root d.1)

omit [∀ a, DecidableEq (D a)] in
/-- Shrinking a root preserves all support requirements directed away from it. -/
theorem upward_replaceRoot (p : JoinTree R S) (d : p.Tables (D := D))
    (hd : p.Upward d) (A : Table D R) (hA : A ⊆ p.root d) :
    p.Upward (p.replaceRoot d A) := by
  induction p with
  | leaf => trivial
  | attach p q h ih _ =>
    refine ⟨ih d.1 hd.1 A hA, hd.2.1, ?_⟩
    simpa only [replaceRoot, root_replaceRoot, Supports] using (fun r hr => hd.2.2 r (hA hr))

/-- The bottom-up pass establishes support from parent to child at every edge. -/
theorem upward_bottomUp (p : JoinTree R S) (d : p.Tables (D := D)) :
    p.Upward (p.bottomUp d) := by
  induction p with
  | leaf => trivial
  | attach p q h ih iq =>
    refine ⟨p.upward_replaceRoot _ (ih d.1) _ (semijoin_subset _ _), iq d.2, ?_⟩
    change Supports (p.root (p.replaceRoot _ _)) _
    rw [root_replaceRoot]
    exact fun r hr => (mem_semijoin.mp hr).2

/-- Given upward support, the top-down pass establishes support in both directions. -/
theorem consistent_topDown (p : JoinTree R S) (d : p.Tables (D := D))
    (hd : p.Upward d) (A : Table D R) (hA : A ⊆ p.root d) :
    p.Consistent (p.topDown d A) := by
  induction p with
  | leaf => trivial
  | attach p q h ih iq =>
    refine ⟨ih d.1 hd.1 A hA, iq d.2 hd.2.1 _ (semijoin_subset _ _), ?_, ?_⟩
    · change Supports (p.root (p.topDown _ _)) (q.root (q.topDown _ _))
      rw [root_topDown, root_topDown]
      intro r hr
      obtain ⟨s, hs, hc⟩ := hd.2.2 r (hA hr)
      exact ⟨s, mem_semijoin.mpr ⟨hs, r, hr, hc.symm⟩, hc⟩
    · change Supports (q.root (q.topDown _ _)) (p.root (p.topDown _ _))
      rw [root_topDown, root_topDown]
      exact fun r hr => (mem_semijoin.mp hr).2

/-- The two passes establish bidirectional edge consistency. -/
theorem consistent_reduce (p : JoinTree R S) (d : p.Tables (D := D)) :
    p.Consistent (p.reduce d) :=
  p.consistent_topDown _ (p.upward_bottomUp d) _ (Finset.Subset.refl _)

omit [DecidableEq Attr] [∀ a, DecidableEq (D a)] in
/-- Restrictions of a common assignment are compatible. -/
theorem compatible_restrictions {V : Finset Attr} (hR : R ⊆ V) (hT : T ⊆ V)
    (t : Row D V) : Compatible (Finset.restrict₂ hR t) (Finset.restrict₂ hT t) := by
  intro a ha hb
  rfl

/-- The bottom-up pass preserves the complete join. -/
theorem evaluate_bottomUp (p : JoinTree R S) (d : p.Tables (D := D)) :
    p.evaluate (p.bottomUp d) = p.evaluate d := by
  induction p with
  | leaf => rfl
  | attach p q h ih iq =>
    ext t
    simp only [bottomUp, evaluate, mem_join,
      mem_evaluate_replaceRoot p _ _ (semijoin_subset _ _)]
    constructor
    · rintro ⟨⟨hp, _⟩, hq⟩
      exact ⟨by simpa only [ih] using hp, by simpa only [iq] using hq⟩
    · rintro ⟨hp, hq⟩
      have hp' : Finset.restrict₂ Finset.subset_union_left t ∈
          p.evaluate (p.bottomUp d.1) := by simpa only [ih] using hp
      have hq' : Finset.restrict₂ Finset.subset_union_right t ∈
          q.evaluate (q.bottomUp d.2) := by simpa only [iq] using hq
      exact ⟨⟨hp', mem_semijoin.mpr ⟨p.root_mem_of_mem_evaluate _ hp',
        _, q.root_mem_of_mem_evaluate _ hq', compatible_restrictions (p.root_subset.trans Finset.subset_union_left)
          (q.root_subset.trans Finset.subset_union_right) t⟩⟩, hq'⟩

/-- The top-down pass retains exactly the results whose root belongs to the supplied table. -/
theorem mem_evaluate_topDown (p : JoinTree R S) (d : p.Tables (D := D))
    (A : Table D R) (hA : A ⊆ p.root d) (t : Row D S) :
    t ∈ p.evaluate (p.topDown d A) ↔
      t ∈ p.evaluate d ∧ Finset.restrict₂ p.root_subset t ∈ A := by
  induction p with
  | leaf => exact ⟨fun h => ⟨hA h, h⟩, fun h => h.2⟩
  | attach p q h ih iq =>
    simp only [topDown, evaluate, mem_join, ih d.1 A hA,
      iq d.2 _ (semijoin_subset _ _)]
    constructor
    · rintro ⟨⟨hp, ha⟩, hq, _⟩
      exact ⟨⟨hp, hq⟩, ha⟩
    · rintro ⟨⟨hp, hq⟩, ha⟩
      exact ⟨⟨hp, ha⟩, hq, mem_semijoin.mpr ⟨q.root_mem_of_mem_evaluate _ hq,
        _, ha, compatible_restrictions (q.root_subset.trans Finset.subset_union_right)
          (p.root_subset.trans Finset.subset_union_left) t⟩⟩

/-- The two semijoin passes preserve the complete natural join. -/
theorem evaluate_reduce (p : JoinTree R S) (d : p.Tables (D := D)) :
    p.evaluate (p.reduce d) = p.evaluate d := by
  calc
    p.evaluate (p.reduce d) = p.evaluate (p.bottomUp d) := by
      ext t
      exact (p.mem_evaluate_topDown _ _ (Finset.Subset.refl _) t).trans
        ⟨And.left, fun ht => ⟨ht, p.root_mem_of_mem_evaluate _ ht⟩⟩
    _ = p.evaluate d := p.evaluate_bottomUp d

/-- Yannakakis evaluation returns exactly the original declarative query result. -/
theorem mem_evaluate_reduce (p : JoinTree R S) (d : p.Tables (D := D)) (t : Row D S) :
    t ∈ p.evaluate (p.reduce d) ↔ p.Satisfies d t := by
  rw [evaluate_reduce, mem_evaluate]

/-- An assignment extends a row, including containment of its schema. -/
@[expose] def Extends {V W : Finset Attr} (r : Row D V) (t : Row D W) : Prop :=
  ∃ h : V ⊆ W, Finset.restrict₂ h t = r

omit [∀ a, DecidableEq (D a)] in
/-- Extension is transitive. -/
theorem Extends.trans {V W X : Finset Attr} {r : Row D V} {s : Row D W} {t : Row D X}
    (h : Extends r s) (k : Extends s t) : Extends r t := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨k, rfl⟩ := k
  exact ⟨h.trans k, rfl⟩

omit [∀ a, DecidableEq (D a)] in
/-- Compatible rows can be glued and the result extends both rows. -/
theorem extends_combine {r : Row D S} {s : Row D U} (h : Compatible r s) :
    Extends r (combine r s) ∧ Extends s (combine r s) :=
  ⟨⟨Finset.subset_union_left, restrict_combine_left r s⟩,
    ⟨Finset.subset_union_right, restrict_combine_right h⟩⟩

omit [∀ a, DecidableEq (D a)] in
/-- Running intersection lifts compatibility of root rows to subtree assignments. -/
theorem compatible_of_separator (sep : S ∩ U ⊆ R ∩ T)
    {r : Row D R} {s : Row D T} {u : Row D S} {v : Row D U}
    (hu : Extends r u) (hv : Extends s v) (hrs : Compatible r s) : Compatible u v := by
  obtain ⟨hr, rfl⟩ := hu
  obtain ⟨hs, rfl⟩ := hv
  intro a ha hb
  obtain ⟨ha', hb'⟩ := Finset.mem_inter.mp (sep (Finset.mem_inter.mpr ⟨ha, hb⟩))
  exact hrs a ha' hb'

/-- A property holds for every row of every relation occurrence. -/
@[expose] def AllRows (P : {V : Finset Attr} → Row D V → Prop) :
    {R S : Finset Attr} → (p : JoinTree R S) → p.Tables (D := D) → Prop
  | _, _, .leaf _, d => ∀ r ∈ (d : Table D _), P r
  | _, _, .attach p q _, d => AllRows P p d.1 ∧ AllRows P q d.2

omit [∀ a, DecidableEq (D a)] in
/-- A property of all rows holds at the root occurrence. -/
theorem AllRows.root {P : {V : Finset Attr} → Row D V → Prop}
    (p : JoinTree R S) (d : p.Tables (D := D)) (h : p.AllRows P d)
    {r : Row D R} (hr : r ∈ p.root d) : P r := by
  induction p with
  | leaf => exact h r hr
  | attach p q sep ih _ => exact ih d.1 h.1 hr

omit [∀ a, DecidableEq (D a)] in
/-- Transport a property of all rows pointwise. -/
theorem AllRows.mono {P Q : {V : Finset Attr} → Row D V → Prop}
    (p : JoinTree R S) (d : p.Tables (D := D)) (h : p.AllRows P d)
    (hPQ : ∀ {V} (r : Row D V), P r → Q r) : p.AllRows Q d := by
  induction p with
  | leaf => exact fun r hr => hPQ r (h r hr)
  | attach p q sep ih iq => exact ⟨ih d.1 h.1, iq d.2 h.2⟩

/-- Every surviving row extends to a complete result tuple. -/
@[expose] def FullReducer (p : JoinTree R S) (d : p.Tables (D := D)) : Prop :=
  p.AllRows (fun r => ∃ t ∈ p.evaluate d, Extends r t) d

/-- On a join tree, bidirectional edge consistency implies the full-reducer property. -/
theorem fullReducer_of_consistent (p : JoinTree R S) (d : p.Tables (D := D))
    (hd : p.Consistent d) : p.FullReducer d := by
  induction p with
  | leaf => exact fun r hr => ⟨r, hr, Finset.Subset.refl _, rfl⟩
  | attach p q sep ih iq =>
    have hl := ih d.1 hd.1
    have hr := iq d.2 hd.2.1
    constructor
    · apply AllRows.mono p d.1 hl
      intro V r hrow
      obtain ⟨u, hu, hru⟩ := hrow
      have hroot := p.root_mem_of_mem_evaluate d.1 hu
      obtain ⟨s, hs, hc⟩ := hd.2.2.1 _ hroot
      obtain ⟨v, hv, hsv⟩ := AllRows.root q d.2 hr hs
      have hcompat : Compatible u v :=
        compatible_of_separator sep ⟨p.root_subset, rfl⟩ hsv hc
      refine ⟨combine u v, ?_, hru.trans (extends_combine hcompat).1⟩
      exact mem_join.mpr ⟨by simpa only [restrict_combine_left] using hu,
        by simpa only [restrict_combine_right hcompat] using hv⟩
    · apply AllRows.mono q d.2 hr
      intro V r hrow
      obtain ⟨v, hv, hrv⟩ := hrow
      have hroot := q.root_mem_of_mem_evaluate d.2 hv
      obtain ⟨s, hs, hc⟩ := hd.2.2.2 _ hroot
      obtain ⟨u, hu, hsu⟩ := AllRows.root p d.1 hl hs
      have hcompat : Compatible u v :=
        compatible_of_separator sep hsu ⟨q.root_subset, rfl⟩ hc.symm
      refine ⟨combine u v, ?_, hrv.trans (extends_combine hcompat).2⟩
      exact mem_join.mpr ⟨by simpa only [restrict_combine_left] using hu,
        by simpa only [restrict_combine_right hcompat] using hv⟩

/-- After the two passes every remaining tuple extends to a full result tuple. -/
theorem reduce_fullReducer (p : JoinTree R S) (d : p.Tables (D := D)) :
    p.FullReducer (p.reduce d) :=
  p.fullReducer_of_consistent _ (p.consistent_reduce d)

/-- Every remaining tuple extends to a result of the original input query. -/
theorem reduced_rows_extend_input (p : JoinTree R S) (d : p.Tables (D := D)) :
    p.AllRows (fun r => ∃ t, p.Satisfies d t ∧ Extends r t) (p.reduce d) := by
  apply AllRows.mono p (p.reduce d) (p.reduce_fullReducer d)
  intro V r hr
  obtain ⟨t, ht, he⟩ := hr
  exact ⟨t, (p.mem_evaluate_reduce d t).mp ht, he⟩

end JoinTree
end Cslib.Database
