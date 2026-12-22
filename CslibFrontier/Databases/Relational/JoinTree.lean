/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Basic.Finite.Sum

/-!
# Rooted join trees

A *join tree* of a family of finite attribute sets (*bags*) is a tree on the members of the family
with the *running-intersection property*: for every attribute, the nodes whose bags contain it
induce a connected subtree. A family of relation schemas has a join tree exactly when the
corresponding full conjunctive query is acyclic.

`JoinTree R S` presents a join tree inductively, with root bag `R` and union of bags `S`, so that
algorithms can recurse on it. A tree is a single bag, or arises by attaching a child subtree to the
root of a tree; attaching needs only the local condition that attributes shared by the two parts
lie in both endpoint bags. Nodes are relation occurrences, so a bag may be repeated.

The local condition is equivalent to running intersection: the underlying graph of a `JoinTree` is
a tree with that property, and every finite tree with that property, rooted at any node, is the
underlying graph of a `JoinTree` with the same bags.

## Main definitions

* `JoinTree`: rooted join trees.
* `JoinTree.Node`, `JoinTree.bag`, `JoinTree.graph`: the nodes, their bags, and the tree on them.

## Main results

* `JoinTree.isTree_graph`, `JoinTree.preconnected_bag`: the underlying graph is a tree with the
  running-intersection property.
* `JoinTree.exists_iso_of_isTree`: every finite rooted tree with the running-intersection property
  is presented by a `JoinTree`.

## References

* [M. Yannakakis, *Algorithms for Acyclic Database Schemes*][Yannakakis1981]
-/

public section

namespace Cslib.Database

variable {Attr : Type*} [DecidableEq Attr]

/-- A rooted join tree, indexed by its root bag and the union of all its bags. -/
inductive JoinTree : Finset Attr → Finset Attr → Type _ where
  /-- A single relation occurrence. -/
  | leaf (S : Finset Attr) : JoinTree S S
  /-- Attach the root of `right` as a child of the root of `left`. Attributes shared by the two
  parts must lie in both endpoint bags. -/
  | attach {R S T U : Finset Attr} (left : JoinTree R S) (right : JoinTree T U)
      (separator : S ∩ U ⊆ R ∩ T) : JoinTree R (S ∪ U)

namespace JoinTree

variable {R S T U : Finset Attr}

/-- The nodes of a join tree, one for each relation occurrence. -/
@[expose] def Node : {R S : Finset Attr} → JoinTree R S → Type
  | _, _, .leaf _ => Unit
  | _, _, .attach p q _ => p.Node ⊕ q.Node

/-- The root node. -/
@[expose] def rootNode : {R S : Finset Attr} → (p : JoinTree R S) → p.Node
  | _, _, .leaf _ => ()
  | _, _, .attach p _ _ => Sum.inl p.rootNode

/-- The attribute set of a node. -/
@[expose] def bag : {R S : Finset Attr} → (p : JoinTree R S) → p.Node → Finset Attr
  | _, _, .leaf S => fun _ => S
  | _, _, .attach p q _ => Sum.elim p.bag q.bag

/-- The underlying graph, with an edge between each child and its parent. -/
@[expose] def graph : {R S : Finset Attr} → (p : JoinTree R S) → SimpleGraph p.Node
  | _, _, .leaf _ => ⊥
  | _, _, .attach p q _ =>
      (p.graph ⊕g q.graph) ⊔ SimpleGraph.edge (.inl p.rootNode) (.inr q.rootNode)

instance finite_node (p : JoinTree R S) : Finite p.Node := by
  induction p with
  | leaf => exact inferInstanceAs (Finite Unit)
  | attach p q _ ihp ihq => exact inferInstanceAs (Finite (p.Node ⊕ q.Node))

@[simp] theorem bag_rootNode (p : JoinTree R S) : p.bag p.rootNode = R := by
  induction p with
  | leaf => rfl
  | attach p q _ ih _ => exact ih

/-- Every bag is contained in the full schema. -/
theorem bag_subset (p : JoinTree R S) (x : p.Node) : p.bag x ⊆ S := by
  induction p with
  | leaf => exact Finset.Subset.refl _
  | attach p q _ ihp ihq =>
    cases x with
    | inl x => exact (ihp x).trans Finset.subset_union_left
    | inr y => exact (ihq y).trans Finset.subset_union_right

/-- The root bag is contained in the full schema. -/
theorem root_subset (p : JoinTree R S) : R ⊆ S := by
  simpa only [bag_rootNode] using p.bag_subset p.rootNode

/-- Every attribute of the full schema occurs in some bag. -/
theorem exists_mem_bag (p : JoinTree R S) {a : Attr} (ha : a ∈ S) : ∃ x, a ∈ p.bag x := by
  induction p with
  | leaf => exact ⟨(), ha⟩
  | attach p q _ ihp ihq =>
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨x, hx⟩ := ihp ha
      exact ⟨.inl x, hx⟩
    · obtain ⟨y, hy⟩ := ihq ha
      exact ⟨.inr y, hy⟩

/-! ### The underlying graph is a join tree -/

/-- The underlying graph of a join tree is a tree. -/
theorem isTree_graph (p : JoinTree R S) : p.graph.IsTree := by
  induction p with
  | leaf => exact @SimpleGraph.IsTree.of_subsingleton Unit _ _ _
  | attach p q _ ihp ihq =>
    refine SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨ihp.connected.sum_sup_edge ihq.connected, ?_⟩
    have hp := (SimpleGraph.isTree_iff_connected_and_card.mp ihp).2
    have hq := (SimpleGraph.isTree_iff_connected_and_card.mp ihq).2
    have hsum := Nat.card_congr (SimpleGraph.edgeSetSumEquiv (G := p.graph) (H := q.graph))
    have hedge : Nat.card ((p.graph ⊕g q.graph) ⊔
        SimpleGraph.edge (Sum.inl p.rootNode) (Sum.inr q.rootNode)).edgeSet =
        Nat.card (p.graph ⊕g q.graph).edgeSet + 1 := by
      rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne Sum.inl_ne_inr,
        Set.union_singleton]
      exact Set.ncard_insert_of_notMem (by simp) (Set.toFinite _)
    have hnode : Nat.card (p.Node ⊕ q.Node) = Nat.card p.Node + Nat.card q.Node := Nat.card_sum
    rw [Nat.card_sum] at hsum
    change Nat.card ((p.graph ⊕g q.graph) ⊔
        SimpleGraph.edge (Sum.inl p.rootNode) (Sum.inr q.rootNode)).edgeSet + 1 =
      Nat.card (p.Node ⊕ q.Node)
    omega

/-- Running intersection: the nodes whose bags contain a given attribute induce a connected
subtree. -/
theorem preconnected_bag (p : JoinTree R S) (a : Attr) :
    (p.graph.induce {x | a ∈ p.bag x}).Preconnected := by
  induction p with
  | leaf => exact fun x y => by rw [Subsingleton.elim (α := {x : Unit // _}) x y]
  | attach p q sep ihp ihq =>
    let G := (attach p q sep).graph.induce {x | a ∈ (attach p q sep).bag x}
    let f : p.graph.induce {x | a ∈ p.bag x} →g G :=
      { toFun := fun x => ⟨.inl x.val, x.property⟩
        map_rel' := fun h => Or.inl h }
    let g : q.graph.induce {x | a ∈ q.bag x} →g G :=
      { toFun := fun y => ⟨.inr y.val, y.property⟩
        map_rel' := fun h => Or.inl h }
    have cross (x : {x | a ∈ p.bag x}) (y : {y | a ∈ q.bag y}) : G.Reachable (f x) (g y) := by
      have h := Finset.mem_inter.mp
        (sep (Finset.mem_inter.mpr ⟨p.bag_subset _ x.property, q.bag_subset _ y.property⟩))
      have hp : a ∈ p.bag p.rootNode := by simpa only [bag_rootNode] using h.1
      have hq : a ∈ q.bag q.rootNode := by simpa only [bag_rootNode] using h.2
      have hadj : G.Adj (f ⟨_, hp⟩) (g ⟨_, hq⟩) :=
        Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, Sum.inl_ne_inr⟩)
      exact ((ihp x ⟨_, hp⟩).map f).trans (hadj.reachable.trans ((ihq ⟨_, hq⟩ y).map g))
    rintro ⟨x | x, hx⟩ ⟨y | y, hy⟩
    · exact (ihp ⟨x, hx⟩ ⟨y, hy⟩).map f
    · exact cross ⟨x, hx⟩ ⟨y, hy⟩
    · exact (cross ⟨y, hy⟩ ⟨x, hx⟩).symm
    · exact (ihq ⟨x, hx⟩ ⟨y, hy⟩).map g

/-! ### Every finite join tree is presented -/

private theorem adj_inl_inl {p : JoinTree R S} {q : JoinTree T U} {sep : S ∩ U ⊆ R ∩ T}
    {x y : p.Node} : (attach p q sep).graph.Adj (.inl x) (.inl y) ↔ p.graph.Adj x y := by
  change ((p.graph ⊕g q.graph) ⊔ SimpleGraph.edge _ _).Adj _ _ ↔ _
  simp [SimpleGraph.edge_adj]

private theorem adj_inr_inr {p : JoinTree R S} {q : JoinTree T U} {sep : S ∩ U ⊆ R ∩ T}
    {x y : q.Node} : (attach p q sep).graph.Adj (.inr x) (.inr y) ↔ q.graph.Adj x y := by
  change ((p.graph ⊕g q.graph) ⊔ SimpleGraph.edge _ _).Adj _ _ ↔ _
  simp [SimpleGraph.edge_adj]

private theorem adj_inl_inr {p : JoinTree R S} {q : JoinTree T U} {sep : S ∩ U ⊆ R ∩ T}
    {x : p.Node} {y : q.Node} :
    (attach p q sep).graph.Adj (.inl x) (.inr y) ↔ x = p.rootNode ∧ y = q.rootNode := by
  change ((p.graph ⊕g q.graph) ⊔ SimpleGraph.edge _ _).Adj _ _ ↔ _
  simp [SimpleGraph.edge_adj]

private theorem adj_inr_inl {p : JoinTree R S} {q : JoinTree T U} {sep : S ∩ U ⊆ R ∩ T}
    {x : p.Node} {y : q.Node} :
    (attach p q sep).graph.Adj (.inr y) (.inl x) ↔ x = p.rootNode ∧ y = q.rootNode :=
  (SimpleGraph.adj_comm ..).trans adj_inl_inr

/-- `Option` distributes over the left summand. -/
private def optionSumLeft (α β : Type*) : Option (α ⊕ β) ≃ Option α ⊕ β where
  toFun
    | none => .inl none
    | some (.inl x) => .inl (some x)
    | some (.inr y) => .inr y
  invFun
    | .inl none => none
    | .inl (some x) => some (.inl x)
    | .inr y => some (.inr y)
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

/-- `Option` distributes over the right summand. -/
private def optionSumRight (α β : Type*) : Option (α ⊕ β) ≃ α ⊕ Option β where
  toFun
    | none => .inr none
    | some (.inl x) => .inl x
    | some (.inr y) => .inr (some y)
  invFun
    | .inr none => none
    | .inl x => some (.inl x)
    | .inr (some y) => some (.inr y)
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

/-- A bag can be attached as a leaf at any node whose bag contains the attributes it shares with
the tree. The nodes of the new tree are the old ones and `none`. -/
private theorem exists_attach_leaf (p : JoinTree R S) (x : p.Node) (B : Finset Attr)
    (h : S ∩ B ⊆ p.bag x) :
    ∃ (V : Finset Attr) (q : JoinTree R V) (e : Option p.Node ≃ q.Node), V = S ∪ B ∧
      (∀ y, q.bag (e (some y)) = p.bag y) ∧ q.bag (e none) = B ∧
      e (some p.rootNode) = q.rootNode ∧
      (∀ y z, q.graph.Adj (e (some y)) (e (some z)) ↔ p.graph.Adj y z) ∧
      ∀ y, q.graph.Adj (e none) (e (some y)) ↔ y = x := by
  induction p with
  | leaf S =>
    refine ⟨_, attach (leaf S) (leaf B) (Finset.Subset.refl _), Equiv.optionEquivSumPUnit Unit,
      rfl, fun _ => rfl, rfl, rfl, fun _ _ => adj_inl_inl, fun y => ?_⟩
    exact adj_inr_inl.trans ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  | @attach R S T U p₁ p₂ sep ih₁ ih₂ =>
    rcases x with x | x
    · have hx : (S ∪ U) ∩ B ⊆ p₁.bag x := h
      obtain ⟨_, q, e, rfl, hb, hB, hr, ha, hn⟩ := ih₁ x fun a ha =>
        hx (Finset.inter_subset_inter_right Finset.subset_union_left ha)
      have sep' : (S ∪ B) ∩ U ⊆ R ∩ T := fun a ha => by
        have := @sep a
        have := @hx a
        have : a ∈ p₁.bag x → a ∈ S := fun h => p₁.bag_subset x h
        grind
      refine ⟨_, attach q p₂ sep', (optionSumLeft _ _).trans (e.sumCongr (.refl _)),
        Finset.union_right_comm .., ?_, hB, congrArg Sum.inl hr, ?_, ?_⟩
      · rintro (y | y)
        exacts [hb y, rfl]
      · rintro (y | y) (z | z)
        · exact adj_inl_inl.trans ((ha y z).trans adj_inl_inl.symm)
        · refine adj_inl_inr.trans (Iff.trans ?_ adj_inl_inr.symm)
          rw [← hr, e.injective.eq_iff, Option.some_inj]
          rfl
        · refine adj_inr_inl.trans (Iff.trans ?_ adj_inr_inl.symm)
          rw [← hr, e.injective.eq_iff, Option.some_inj]
          rfl
        · exact adj_inr_inr.trans adj_inr_inr.symm
      · rintro (y | y)
        · exact adj_inl_inl.trans ((hn y).trans Sum.inl_injective.eq_iff.symm)
        · refine adj_inl_inr.trans (iff_of_false (fun hy => ?_) Sum.inr_ne_inl)
          exact Option.some_ne_none _ (e.injective (hy.1.trans hr.symm)).symm
    · have hx : (S ∪ U) ∩ B ⊆ p₂.bag x := h
      obtain ⟨_, q, e, rfl, hb, hB, hr, ha, hn⟩ := ih₂ x fun a ha =>
        hx (Finset.inter_subset_inter_right Finset.subset_union_right ha)
      have sep' : S ∩ (U ∪ B) ⊆ R ∩ T := fun a ha => by
        have := @sep a
        have := @hx a
        have : a ∈ p₂.bag x → a ∈ U := fun h => p₂.bag_subset x h
        grind
      refine ⟨_, attach p₁ q sep', (optionSumRight _ _).trans (Equiv.sumCongr (.refl _) e),
        (Finset.union_assoc ..).symm, ?_, hB, rfl, ?_, ?_⟩
      · rintro (y | y)
        exacts [rfl, hb y]
      · rintro (y | y) (z | z)
        · exact adj_inl_inl.trans adj_inl_inl.symm
        · refine adj_inl_inr.trans (Iff.trans ?_ adj_inl_inr.symm)
          rw [← hr, e.injective.eq_iff, Option.some_inj]
          rfl
        · refine adj_inr_inl.trans (Iff.trans ?_ adj_inr_inl.symm)
          rw [← hr, e.injective.eq_iff, Option.some_inj]
          rfl
        · exact adj_inr_inr.trans ((ha y z).trans adj_inr_inr.symm)
      · rintro (y | y)
        · refine adj_inr_inl.trans (iff_of_false (fun hy => ?_) Sum.inl_ne_inr)
          exact Option.some_ne_none _ (e.injective (hy.2.trans hr.symm)).symm
        · exact adj_inr_inr.trans ((hn y).trans Sum.inr_injective.eq_iff.symm)

/-- In a tree with running intersection, removing a leaf keeps running intersection. -/
private theorem preconnected_induce_compl_leaf {ι : Type*} {T : SimpleGraph ι} {l n : ι}
    (hn : ∀ i, T.Adj l i → i = n) (hln : l ≠ n) (A : Set ι) (hA : (T.induce A).Preconnected) :
    ((T.induce {l}ᶜ).induce {i | i.val ∈ A}).Preconnected := by
  rintro ⟨⟨x, hxl⟩, hx⟩ ⟨⟨y, hyl⟩, hy⟩
  let G := (T.induce {l}ᶜ).induce {i | i.val ∈ A}
  have key (z : A) (hz : (T.induce A).Reachable ⟨x, hx⟩ z) :
      ∃ (w : ι) (hwl : w ≠ l) (hw : w ∈ A), (z.val ≠ l → z.val = w) ∧ (z.val = l → w = n) ∧
        G.Reachable ⟨⟨x, hxl⟩, hx⟩ ⟨⟨w, hwl⟩, hw⟩ := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hz
    induction hz with
    | refl => exact ⟨x, hxl, hx, fun _ => rfl, fun h => absurd h hxl, .refl _⟩
    | @tail z z' _ hadj ih =>
      obtain ⟨w, hwl, hw, h₁, h₂, hr⟩ := ih
      have hadj' : T.Adj z.val z'.val := hadj
      by_cases hz' : z'.val = l
      · have hzn := hn z.val (hz' ▸ hadj'.symm)
        have hzw := h₁ (hzn ▸ hln.symm)
        exact ⟨w, hwl, hw, fun h => absurd hz' h, fun _ => hzw ▸ hzn, hr⟩
      · refine ⟨z'.val, hz', z'.property, fun _ => rfl, fun h => absurd h hz', ?_⟩
        by_cases hz : z.val = l
        · have hw' : w = z'.val := (h₂ hz).trans (hn _ (hz ▸ hadj')).symm
          subst hw'
          exact hr
        · have hw' : z.val = w := h₁ hz
          subst hw'
          exact hr.trans (SimpleGraph.Adj.reachable (G := G) hadj')
  obtain ⟨w, hwl, hw, h₁, -, hr⟩ := key ⟨y, hy⟩ (hA _ _)
  have hyw : y = w := h₁ hyl
  subst hyw
  exact hr

/-- Every finite tree with the running-intersection property, rooted at any node, is presented by
a `JoinTree` with the same bags. -/
theorem exists_iso_of_isTree {ι : Type*} [Finite ι] {T : SimpleGraph ι} (hT : T.IsTree)
    (bag : ι → Finset Attr) (hbag : ∀ a, (T.induce {i | a ∈ bag i}).Preconnected) (r : ι) :
    ∃ (S : Finset Attr) (p : JoinTree (bag r) S) (e : p.graph ≃g T),
      (∀ x, p.bag x = bag (e x)) ∧ e p.rootNode = r := by
  classical
  induction hN : Nat.card ι generalizing ι with
  | zero => exact absurd hN (Nat.card_pos_iff.mpr ⟨⟨r⟩, inferInstance⟩).ne'
  | succ N ih =>
    have := Fintype.ofFinite ι
    rcases subsingleton_or_nontrivial ι with hs | hs
    · let e : Unit ≃ ι := ⟨fun _ => r, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩
      refine ⟨_, leaf (bag r), ⟨e, fun {a b} => ?_⟩,
        fun _ => rfl, rfl⟩
      exact iff_of_false (fun h => h.ne rfl) (fun h => h.ne rfl)
    obtain ⟨l, hlr, hl⟩ : ∃ l, l ≠ r ∧ T.degree l = 1 := by
      obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
      by_cases h : u = r
      exacts [⟨v, h ▸ huv.symm, hv⟩, ⟨u, h, hu⟩]
    obtain ⟨n, hln, hn⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
    have hcard : Nat.card ({l}ᶜ : Set ι) = N := by
      have := Set.ncard_compl ({l} : Set ι)
      rw [Set.ncard_singleton, hN] at this
      exact this
    obtain ⟨S, p, e, hb, hr⟩ := ih
      (T := T.induce {l}ᶜ)
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩
      (fun i => bag i.val)
      (fun a => preconnected_induce_compl_leaf hn hln.ne {i | a ∈ bag i} (hbag a))
      ⟨r, hlr.symm⟩ hcard
    let x := e.symm ⟨n, hln.ne'⟩
    -- An attribute of the leaf that occurs elsewhere also occurs at its neighbour.
    have hsep : S ∩ bag l ⊆ p.bag x := by
      intro a ha
      obtain ⟨haS, hal⟩ := Finset.mem_inter.mp ha
      obtain ⟨y, hy⟩ := p.exists_mem_bag haS
      rw [hb] at hy
      obtain ⟨w⟩ := hbag a ⟨l, hal⟩ ⟨(e y).val, hy⟩
      have hadj := w.adj_snd (SimpleGraph.Walk.not_nil_of_ne fun h =>
        (e y).property (congrArg Subtype.val h).symm)
      rw [hb, e.apply_symm_apply]
      exact hn _ hadj ▸ w.snd.property
    obtain ⟨V, q, f, -, hqb, hqB, hqr, hqa, hqn⟩ := p.exists_attach_leaf x (bag l) hsep
    let g : Option ({l}ᶜ : Set ι) ≃ ι :=
      { toFun := fun o => o.elim l Subtype.val
        invFun := fun i => if h : i = l then none else some ⟨i, h⟩
        left_inv := by
          rintro (_ | ⟨i, hi⟩)
          exacts [dite_eq_left rfl, dite_eq_right hi]
        right_inv := fun i => by by_cases h : i = l <;> simp [h] }
    let E : q.Node ≃ ι := f.symm.trans (e.toEquiv.optionCongr.trans g)
    have hEn : E (f none) = l := by simp [E, g]
    have hEs (y : p.Node) : E (f (some y)) = (e y).val := by simp [E, g]
    have hx (y : p.Node) : y = x ↔ (e y).val = n := by
      rw [← e.injective.eq_iff, e.apply_symm_apply, Subtype.ext_iff]
    have hll (y : p.Node) : T.Adj l (e y).val ↔ y = x :=
      ⟨fun h => (hx y).mpr (hn _ h), fun h => (hx y).mp h ▸ hln⟩
    refine ⟨V, q, ⟨E, fun {a b} => ?_⟩, fun a => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := f.surjective a
      obtain ⟨b, rfl⟩ := f.surjective b
      rcases a with _ | a <;> rcases b with _ | b
      · exact iff_of_false (fun h => h.ne rfl) (fun h => h.ne rfl)
      · rw [hEn, hEs, hqn, hll]
      · rw [hEn, hEs, T.adj_comm, q.graph.adj_comm, hqn, hll]
      · rw [hEs, hEs, hqa]
        exact e.map_rel_iff
    · obtain ⟨a, rfl⟩ := f.surjective a
      change q.bag _ = bag (E _)
      rcases a with _ | a
      · rw [hEn, hqB]
      · rw [hEs, hqb, hb]
    · change E q.rootNode = r
      rw [← hqr, hEs, hr]

end JoinTree
end Cslib.Database
