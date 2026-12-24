# Databases topic 6: Dependencies, schema design and the chase

**Which rules must data obey, and how should we split it into tables?**

## Already in the library

- Functional dependencies and Armstrong's axioms (M1):
  [Dependency/Functional.lean](../../CslibFrontier/Databases/Dependency/Functional.lean)
- Attribute closure, which decides derivability and, over columns with at least two values,
  implication (M2):
  [Dependency/AttributeClosure.lean](../../CslibFrontier/Databases/Dependency/AttributeClosure.lean)
- No normal-form or chase development was found

## Milestones

Each milestone is one small pull request with a theorem a reader can recognise.

| Milestone | Result | Needs |
|---|---|---|
| M1 | Functional dependencies, and **Armstrong's axioms** are sound and complete | nothing new |
| M2 | The attribute-closure algorithm computes every implied attribute | M1 |
| M3 | A two-way split is lossless exactly when the shared columns determine one side | M1 |
| M4 | BCNF decomposition terminates and is lossless, but can lose dependencies | M3 |
| M5 | 3NF synthesis is lossless and keeps dependencies | M2, M3 |
| M6 | Multivalued and join dependencies, and fourth normal form | M3 |
| M7 | The chase gives a universal model and terminates for weakly acyclic dependencies | topic 2 M4 |
| M8 | Incomplete data: naive evaluation gives certain answers for unions of conjunctive queries | topic 2 M3, M4 |

New theorems and algorithms for this topic are added as new rows.

## Lemmas to share

- M3: factor the two-row table out of the private `derivable_of_implies` in
  [Dependency/Functional.lean](../../CslibFrontier/Databases/Dependency/Functional.lean) into a
  public lemma instead of copying it. The "only if" half needs one table that violates both
  `S ∩ T → S` and `S ∩ T → T`, and `implies_iff_derivable` gives a counterexample for one
  dependency at a time.

## Easy to get wrong

- Completeness of Armstrong's axioms needs at least two values in every column.
- Finite and unrestricted implication can differ; each statement must say which it means.

## Sources to check

Not yet verified: confirm the statement and locator in the source before citing it.

- Armstrong (1974)
- Fagin, Kolaitis, Miller and Popa (2005)
