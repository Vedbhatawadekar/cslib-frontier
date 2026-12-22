/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/

module
-- upstream: local-only (executable examples)

public import CslibFrontier.Databases.Relational.Yannakakis

/-! Concrete tree clients: both passes must remove rows, and results are checked exactly. -/

public section

open Cslib.Database

namespace DatabaseYannakakisTests

abbrev rootSchema : Finset Nat := {0, 1}
abbrev childSchema : Finset Nat := {1, 2}
abbrev lastSchema : Finset Nat := {2, 3}

def row (S : Finset Nat) (a b c d : Nat) : Row (fun _ : Nat => Nat) S :=
  S.restrict fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

abbrev childTree : JoinTree childSchema (childSchema ∪ lastSchema) :=
  .attach (.leaf childSchema) (.leaf lastSchema) (by decide)

abbrev chain : JoinTree rootSchema (rootSchema ∪ (childSchema ∪ lastSchema)) :=
  .attach (.leaf rootSchema) childTree (by decide)

-- The root's B=9 row has no child; the child's B=8 row has support below but no parent.
def rootRows : Table (fun _ : Nat => Nat) rootSchema :=
  {row rootSchema 10 7 0 0, row rootSchema 20 9 0 0}

def childRows : Table (fun _ : Nat => Nat) childSchema :=
  {row childSchema 0 7 30 0, row childSchema 0 8 40 0}

def lastRows : Table (fun _ : Nat => Nat) lastSchema :=
  {row lastSchema 0 0 30 100, row lastSchema 0 0 40 200}

def input : chain.Tables (fun _ => Nat) :=
  (rootRows, (childRows, lastRows))

example : chain.root (chain.bottomUp input) = {row rootSchema 10 7 0 0} := by decide

-- Bottom-up alone leaves the unsupported B=8 branch; top-down must remove it.
example : chain.reduce input =
    ({row rootSchema 10 7 0 0},
      ({row childSchema 0 7 30 0}, {row lastSchema 0 0 30 100})) := by decide

example : chain.evaluate (chain.reduce input) =
    {row (rootSchema ∪ (childSchema ∪ lastSchema)) 10 7 30 100} := by decide

-- An empty leaf propagates through both passes to empty every occurrence.
example : chain.reduce (rootRows, (childRows, ∅)) = (∅, (∅, ∅)) := by decide

example : (JoinTree.leaf rootSchema).reduce rootRows = rootRows := by rfl

abbrev leftBranch : JoinTree rootSchema (rootSchema ∪ childSchema) :=
  .attach (.leaf rootSchema) (.leaf childSchema) (by decide)

abbrev siblingSchema : Finset Nat := {1, 3}

abbrev branching : JoinTree rootSchema ((rootSchema ∪ childSchema) ∪ siblingSchema) :=
  .attach leftBranch (.leaf siblingSchema) (by decide)

-- Both siblings must use the final root table, including reductions by the other sibling.
example : branching.reduce
    ((rootRows, childRows), {row siblingSchema 0 7 0 100, row siblingSchema 0 9 0 200}) =
    (({row rootSchema 10 7 0 0}, {row childSchema 0 7 30 0}),
      {row siblingSchema 0 7 0 100}) := by decide

example : branching.evaluate (branching.reduce
    ((rootRows, childRows), {row siblingSchema 0 7 0 100, row siblingSchema 0 9 0 200})) =
    {row ((rootSchema ∪ childSchema) ∪ siblingSchema) 10 7 30 100} := by decide

-- The triangle's closing attribute violates the separator condition.
example : ¬ ((rootSchema ∪ childSchema) ∩ ({0, 2} : Finset Nat) ⊆
    rootSchema ∩ {0, 2}) := by decide

-- Running intersection is needed for full reduction. On the triangle, every pair of tables is
-- consistent, so semijoins remove nothing, yet the join is empty.
def r01 : Table (fun _ : Nat => Nat) {0, 1} := {row _ 0 0 0 0, row _ 1 1 0 0}
def r12 : Table (fun _ : Nat => Nat) {1, 2} := {row _ 0 0 0 0, row _ 0 1 1 0}
def r02 : Table (fun _ : Nat => Nat) {0, 2} := {row _ 0 0 1 0, row _ 1 0 0 0}

example : semijoin r01 r12 = r01 ∧ semijoin r12 r01 = r12 ∧ semijoin r01 r02 = r01 ∧
    semijoin r02 r01 = r02 ∧ semijoin r12 r02 = r12 ∧ semijoin r02 r12 = r02 ∧
    join (join r01 r12) r02 = ∅ := by decide

end DatabaseYannakakisTests
