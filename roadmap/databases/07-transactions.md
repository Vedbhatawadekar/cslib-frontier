# Databases topic 7: Transactions and concurrency control

**When is it safe for transactions to run at the same time?**

## Already in the library

- `Computability/Distributed/Transactions`: multi-version histories, dependency graphs, isolation anomalies
- Serializable exactly when acyclic; snapshot isolation; serializable snapshot isolation; strong strict two-phase locking
- Some of these are marked upstream as steps whose sources are not yet verified

## Milestones

Each milestone is one small pull request with a theorem a reader can recognise.

| Milestone | Result | Needs |
|---|---|---|
| M1 | Single-version schedules: conflict serializable exactly when the precedence graph is acyclic | nothing new |
| M2 | Two-phase locking, with locks released before commit, gives conflict serializability | M1 |
| M3 | Recoverable, cascadeless and strict schedules form a strict hierarchy | M1 |
| M4 | View serializability is strictly weaker than conflict serializability, and NP-complete to test | M1 |
| M5 | Timestamp ordering and optimistic validation give serializability | M1 |
| M6 | Deadlock: wait-for cycles, and why wait-die and wound-wait avoid them | M2 |

New theorems and algorithms for this topic are added as new rows.

## Easy to get wrong

- Reuse the existing histories and dependency graphs; a parallel copy would be rejected in review.

## Sources to check

Not yet verified: confirm the statement and locator in the source before citing it.

- Eswaran, Gray, Lorie and Traiger (1976)
- Bernstein, Hadzilacos and Goodman (1987)
- Kung and Robinson (1981)
