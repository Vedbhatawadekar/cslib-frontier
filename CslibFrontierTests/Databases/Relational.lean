/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/

module
-- upstream: local-only (executable examples)

public import CslibFrontier.Databases.Relational.Basic

/-! Concrete finite-table clients over the infinite domain of natural numbers. -/

public section

open Cslib.Database

namespace DatabaseRelationalTests

def leftSchema : Finset Nat := {0, 1}
def rightSchema : Finset Nat := {1, 2}

def leftRow (a b : Nat) : Row (fun _ : Nat => Nat) leftSchema :=
  fun i => if i.val = 0 then a else b

def rightRow (b c : Nat) : Row (fun _ : Nat => Nat) rightSchema :=
  fun i => if i.val = 1 then b else c

def leftTable : Table (fun _ : Nat => Nat) leftSchema :=
  {leftRow 10 7, leftRow 20 9}

def rightTable : Table (fun _ : Nat => Nat) rightSchema :=
  {rightRow 7 30}

-- Only the row whose shared attribute is 7 survives.
example : semijoin leftTable rightTable = {leftRow 10 7} := by decide

-- The actual result is exactly one combined row, not merely an equal cardinality.
example : join leftTable rightTable = {combine (leftRow 10 7) (rightRow 7 30)} := by
  decide

example : join (semijoin leftTable rightTable) rightTable =
    {combine (leftRow 10 7) (rightRow 7 30)} := by decide

example : semijoin leftTable (∅ : Table (fun _ : Nat => Nat) rightSchema) = ∅ := by
  decide

example : join leftTable ({rightRow 42 30} : Table (fun _ : Nat => Nat) rightSchema) =
    ∅ := by decide

-- Projection does not distribute over difference: two different rows can agree on the kept column.
example :
    project (S := {0}) (T := leftSchema) (by decide) ({leftRow 10 7} \ {leftRow 10 9}) ≠
      project (by decide) {leftRow 10 7} \ project (by decide) {leftRow 10 9} := by decide

-- `gcongr` proves a projected join monotone in both tables, using the tags on `join` and `project`.
example {S : Finset Nat} (h : S ⊆ leftSchema ∪ rightSchema)
    {R R' : Table (fun _ : Nat => Nat) leftSchema} {Q Q' : Table (fun _ : Nat => Nat) rightSchema}
    (hR : R ⊆ R') (hQ : Q ⊆ Q') : project h (join R Q) ⊆ project h (join R' Q') := by
  gcongr

-- Regrouping joins under a projection, the shape of a conjunctive query's answers.
example {S T V X : Finset Nat} (h : X ⊆ S ∪ T ∪ V) (h' : X ⊆ S ∪ (T ∪ V))
    (R : Table (fun _ : Nat => Nat) S) (Q : Table (fun _ : Nat => Nat) T)
    (U : Table (fun _ : Nat => Nat) V) :
    project h (join (join R Q) U) = project h' (join R (join Q U)) := by
  rw [join_assoc, project_project]

-- Swapping two tables inside a further join: `project_join` moves the reindexing outside.
example {S T V : Finset Nat} (R : Table (fun _ : Nat => Nat) S)
    (Q : Table (fun _ : Nat => Nat) T) (U : Table (fun _ : Nat => Nat) V) :
    join (join Q R) U =
      project (Finset.union_subset_union_left (Finset.union_comm T S).subset)
        (join (join R Q) U) := by
  rw [join_comm Q R, project_join (Finset.union_comm T S).subset (Finset.Subset.refl V)
    (Finset.inter_subset_inter_right (Finset.union_comm S T).subset), project_self]

-- Both inputs can be projected before joining, under any projection they still support.
example {S T A B X : Finset Nat} (hA : A ⊆ S) (hB : B ⊆ T) (h : S ∩ T ⊆ A ∩ B) (hX : X ⊆ A ∪ B)
    (R : Table (fun _ : Nat => Nat) S) (Q : Table (fun _ : Nat => Nat) T) :
    project (hX.trans (Finset.union_subset_union hA hB)) (join R Q) =
      project hX (join (project hA R) (project hB Q)) := by
  rw [← project_join hA hB h, project_project]

-- Dropping the shared attribute on one side only already invents a row.
example :
    project (S := leftSchema ∪ {2}) (T := leftSchema ∪ rightSchema) (by decide)
        (join {leftRow 10 7} {rightRow 8 30}) ≠
      join (project (Finset.Subset.refl leftSchema) {leftRow 10 7})
        (project (S := {2}) (T := rightSchema) (by decide) {rightRow 8 30}) := by decide

-- The one-row table over no attributes is a unit.
example : join leftTable (Finset.univ : Table (fun _ : Nat => Nat) ∅) =
    project (by decide) leftTable :=
  join_unit _ Finset.univ_nonempty

-- A nullary row exists even when every attribute's value type is empty.
def nullaryRow : Row (fun _ : Nat => Empty) ∅ :=
  fun i => False.elim (Finset.notMem_empty i.val i.property)

example : semijoin ({nullaryRow} : Table (fun _ : Nat => Empty) ∅) {nullaryRow} =
    {nullaryRow} := by decide

-- Disjoint schemas impose no equality constraint, so any right row is a match.
def unaryLeft : Row (fun _ : Nat => Nat) {0} := fun _ => 5
def unaryRight : Row (fun _ : Nat => Nat) {1} := fun _ => 12

example : semijoin ({unaryLeft} : Table (fun _ : Nat => Nat) {0}) {unaryRight} =
    {unaryLeft} := by decide

-- Different columns can carry different types.
abbrev columnType : Bool → Type
  | false => Bool
  | true => Nat

instance (a : Bool) : DecidableEq (columnType a) :=
  match a with
  | false => inferInstanceAs (DecidableEq Bool)
  | true => inferInstanceAs (DecidableEq Nat)

def typedValue : (a : Bool) → columnType a
  | false => false
  | true => 7

def typedRow : Row columnType {false, true} := fun a => typedValue a.val

example : semijoin ({typedRow} : Table columnType {false, true}) {typedRow} =
    {typedRow} := by decide

end DatabaseRelationalTests
