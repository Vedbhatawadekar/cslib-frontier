# Databases topic 3: Query languages, expressive power and Datalog

**Which questions can each query language ask?**

## Already in the library

- Mathlib first-order logic; Ehrenfeucht–Fraïssé games; Hanf and Gaifman locality
- Transitive closure is not first-order definable (`Logics/FirstOrder/Locality/Reachability`)
- Trakhtenbrot, Immerman–Vardi and Abiteboul–Vianu theorems
- First-order logic with least, inflationary and partial fixed points
- Datalog programs as true-or-false sentences (`Logics/SecondOrder/Horn/PebbleGame`)

## Milestones

Each milestone is one small pull request with a theorem a reader can recognise.

| Milestone | Result | Needs |
|---|---|---|
| M1 | Relational calculus over instances: active-domain semantics and domain independence | topic 1 M3 |
| M2 | **Codd's theorem**: algebra and calculus express the same queries | M1, topic 1 M4 |
| M3 | Algebra cannot express transitive closure, and query equivalence is undecidable | M2 |
| M4 | Datalog queries: least-model and least-fixed-point answers agree | topic 1 M3 |
| M5 | Naive and semi-naive evaluation compute those answers | M4 |
| M6 | Stratified negation does not depend on the chosen stratification | M4 |
| M7 | Magic-sets rewriting preserves the answers to the goal | M4 |

New theorems and algorithms for this topic are added as new rows.

## Easy to get wrong

- The existing Datalog programs decide a sentence; a query has to return a table.

## Sources to check

Not yet verified: confirm the statement and locator in the source before citing it.

- Codd (1972)
- Abiteboul, Hull and Vianu, *Foundations of Databases*, Part D
