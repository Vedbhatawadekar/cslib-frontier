# Databases topic 4: Join algorithms

**How large can a join be, and how do we compute it without waste?**

## Already in the library

- Join trees and Yannakakis' algorithm (`Databases/Relational`)
- Shearer's lemma, including its counting form (`Probability/Shearer`)
- Loomis–Whitney inequality; tree decompositions of graphs

## Milestones

Each milestone is one small pull request with a theorem a reader can recognise.

| Milestone | Result | Needs |
|---|---|---|
| M1 | GYO ear removal empties a query's hypergraph exactly when a join tree exists | nothing new |
| M2 | After full reduction, no intermediate join is larger than the final answer | nothing new |
| M3 | Yannakakis with projected outputs (free-connex queries) | M2 |
| M4 | **AGM bound** on join size from fractional edge covers, using Shearer | nothing new |
| M5 | The AGM bound is tight | M4 |
| M6 | A triangle instance where every pairwise join order builds a quadratic table | nothing new |
| M7 | **Generic join** is correct and worst-case optimal | M4 |
| M8 | Hypertree width and bounded-width evaluation | M1, M4 |

New theorems and algorithms for this topic are added as new rows.

## Easy to get wrong

- Correctness and cost go in separate statements; a count of search steps is not a running time.
- Empty tables with exponent zero need care in the AGM bound.

## Sources to check

Not yet verified: confirm the statement and locator in the source before citing it.

- Beeri, Fagin, Maier and Yannakakis (1983)
- Atserias, Grohe and Marx (2008)
- Ngo, Porat, Ré and Rudra (2012)
