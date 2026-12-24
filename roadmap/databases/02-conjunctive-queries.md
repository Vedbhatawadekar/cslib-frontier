# Databases topic 2: Conjunctive queries and containment

**When does one query always return a subset of another's answers?**

## Already in the library

- `Computability/Complexity/Problems/Coloring`: `ThreeColoring_npComplete`
- No conjunctive-query or containment development was found

## Milestones

Each milestone is one small pull request with a theorem a reader can recognise.

| Milestone | Result | Needs |
|---|---|---|
| M1 | Conjunctive queries and their answers over a database instance | topic 1 M3 |
| M2 | Answers are the projection of the join of the atoms; acyclic queries run through Yannakakis | M1 |
| M3 | Monotonicity, and unions of conjunctive queries | M1 |
| M4 | **Homomorphism theorem** (Chandra–Merlin) | M1 |
| M5 | Containment of unions (Sagiv–Yannakakis) | M3, M4 |
| M6 | Every query has a minimal equivalent, unique up to isomorphism | M4 |
| M7 | Containment is NP-complete | M4 |

New theorems and algorithms for this topic are added as new rows.

## Easy to get wrong

- Queries use one value type; tables stay typed per column.
- The homomorphism theorem needs enough values: it is false over a one-element type.

## Sources to check

Not yet verified: confirm the statement and locator in the source before citing it.

- Chandra and Merlin (1977)
- Sagiv and Yannakakis (1980)
