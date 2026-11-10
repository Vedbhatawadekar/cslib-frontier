/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/
import CslibFrontier.Databases.Relational.Basic

/-! Concrete finite-table clients over the infinite domain of natural numbers. -/

open Cslib.Database

namespace DatabaseRelationalTests

private def leftSchema : Finset Nat := {0, 1}
private def rightSchema : Finset Nat := {1, 2}

private def leftRow (a b : Nat) : Row (fun _ : Nat => Nat) leftSchema :=
  fun i => if i.1 = 0 then a else b

private def rightRow (b c : Nat) : Row (fun _ : Nat => Nat) rightSchema :=
  fun i => if i.1 = 1 then b else c

private def leftTable : Table (fun _ : Nat => Nat) leftSchema :=
  {leftRow 10 7, leftRow 20 9}

private def rightTable : Table (fun _ : Nat => Nat) rightSchema :=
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

-- A nullary row exists even when every attribute's value type is empty.
private def nullaryRow : Row (fun _ : Nat => Empty) ∅ :=
  fun i => False.elim (Finset.notMem_empty i.1 i.2)

example : semijoin ({nullaryRow} : Table (fun _ : Nat => Empty) ∅) {nullaryRow} =
    {nullaryRow} := by decide

-- Disjoint schemas impose no equality constraint, so any right row is a match.
private def unaryLeft : Row (fun _ : Nat => Nat) {0} := fun _ => 5
private def unaryRight : Row (fun _ : Nat => Nat) {1} := fun _ => 12

example : semijoin ({unaryLeft} : Table (fun _ : Nat => Nat) {0}) {unaryRight} =
    {unaryLeft} := by decide

-- Different columns can carry different types.
private abbrev columnType : Bool → Type
  | false => Bool
  | true => Nat

private instance (a : Bool) : DecidableEq (columnType a) :=
  match a with
  | false => inferInstanceAs (DecidableEq Bool)
  | true => inferInstanceAs (DecidableEq Nat)

private def typedValue : (a : Bool) → columnType a
  | false => false
  | true => 7

private def typedRow : Row columnType {false, true} := fun a => typedValue a.1

example : semijoin ({typedRow} : Table columnType {false, true}) {typedRow} =
    {typedRow} := by decide

end DatabaseRelationalTests
