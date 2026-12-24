# Databases topic 9: Storage, indexing and query execution

**How is data laid out, and what does a query cost?**

## Already in the library

- B-trees and B+-trees, including range queries (`DataStructure/BTree`, `BPlusTree`)
- Bloom and quotient filters, Count-Min, paging policies (`DataStructure`)
- Sorting algorithms and the Word-RAM model

## Milestones

Each milestone is one small pull request with a theorem a reader can recognise.

| Milestone | Result | Needs |
|---|---|---|
| M1 | An I/O cost model and the external merge sort bound | nothing new |
| M2 | Nested-loop, sort-merge and hash joins agree with `join`, with their I/O costs | M1 |
| M3 | B+-tree search and range-scan I/O costs | M1 |
| M4 | Log-structured merge trees: reads see the newest value through compaction; write cost | M1 |
| M5 | Extendible and linear hashing | M1 |
| M6 | Join-order dynamic programming finds a cheapest plan for a stated cost model | topic 1 M2 |

New theorems and algorithms for this topic are added as new rows.

## Easy to get wrong

- A cost theorem must name what it counts.

## Sources to check

Not yet verified: confirm the statement and locator in the source before citing it.

- Aggarwal and Vitter (1988)
- Selinger et al. (1979)
- O'Neil et al. (1996)
