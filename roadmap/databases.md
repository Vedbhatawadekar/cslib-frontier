# Roadmap: Databases

The plan to formalize database theory and database systems in Lean, in one place.

Each topic has one long-lived draft pull request on this fork, its workspace. Each milestone also goes to the main project as its own small pull request. A box is ticked only when that pull request has merged.

## 1. Relational model and algebra

*What is a table, and what can we do with tables?*

Topic pull request: [#1](https://github.com/Vedbhatawadekar/cslib-frontier/pull/1) (branch `db/01-relational-algebra`, [plan](https://github.com/Vedbhatawadekar/cslib-frontier/blob/db/01-relational-algebra/roadmap/databases/01-relational-algebra.md))

M1 and M2 are on the topic branch and are waiting for independent review. Neither has gone to the main project. M3 waits until M1 has merged there.

- [ ] **M1** Join distributes over union and difference, selection pushes below join, and join and projection are monotone; the other selection laws are plain `Finset` facts
- [ ] **M2** Join laws (commutative, associative, unit) and pushing projection through join (needs M1)
- [ ] **M3** Renaming, database instances and the active domain (needs M1)
- [ ] **M4** Relational algebra expressions, their evaluation, and that answers stay in the active domain (needs M3)
- [ ] **M5** On NULL-free select-project-join-union queries, SQL answers without duplicates equal set answers (needs M4)

## 2. Conjunctive queries and containment

*When does one query always return a subset of another's answers?*

Topic pull request: [#2](https://github.com/Vedbhatawadekar/cslib-frontier/pull/2) (branch `db/02-conjunctive-queries`, [plan](https://github.com/Vedbhatawadekar/cslib-frontier/blob/db/02-conjunctive-queries/roadmap/databases/02-conjunctive-queries.md))

- [ ] **M1** Conjunctive queries and their answers over a database instance (needs topic 1 M3)
- [ ] **M2** Answers are the projection of the join of the atoms; acyclic queries run through Yannakakis (needs M1)
- [ ] **M3** Monotonicity, and unions of conjunctive queries (needs M1)
- [ ] **M4** **Homomorphism theorem** (Chandra–Merlin) (needs M1)
- [ ] **M5** Containment of unions (Sagiv–Yannakakis) (needs M3, M4)
- [ ] **M6** Every query has a minimal equivalent, unique up to isomorphism (needs M4)
- [ ] **M7** Containment is NP-complete (needs M4)

## 3. Query languages, expressive power and Datalog

*Which questions can each query language ask?*

Topic pull request: [#3](https://github.com/Vedbhatawadekar/cslib-frontier/pull/3) (branch `db/03-expressiveness-datalog`, [plan](https://github.com/Vedbhatawadekar/cslib-frontier/blob/db/03-expressiveness-datalog/roadmap/databases/03-expressiveness-datalog.md))

- [ ] **M1** Relational calculus over instances: active-domain semantics and domain independence (needs topic 1 M3)
- [ ] **M2** **Codd's theorem**: algebra and calculus express the same queries (needs M1, topic 1 M4)
- [ ] **M3** Algebra cannot express transitive closure, and query equivalence is undecidable (needs M2)
- [ ] **M4** Datalog queries: least-model and least-fixed-point answers agree (needs topic 1 M3)
- [ ] **M5** Naive and semi-naive evaluation compute those answers (needs M4)
- [ ] **M6** Stratified negation does not depend on the chosen stratification (needs M4)
- [ ] **M7** Magic-sets rewriting preserves the answers to the goal (needs M4)

## 4. Join algorithms

*How large can a join be, and how do we compute it without waste?*

Topic pull request: [#4](https://github.com/Vedbhatawadekar/cslib-frontier/pull/4) (branch `db/04-join-algorithms`, [plan](https://github.com/Vedbhatawadekar/cslib-frontier/blob/db/04-join-algorithms/roadmap/databases/04-join-algorithms.md))

- [ ] **M1** GYO ear removal empties a query's hypergraph exactly when a join tree exists
- [ ] **M2** After full reduction, no intermediate join is larger than the final answer
- [ ] **M3** Yannakakis with projected outputs (free-connex queries) (needs M2)
- [ ] **M4** **AGM bound** on join size from fractional edge covers, using Shearer
- [ ] **M5** The AGM bound is tight (needs M4)
- [ ] **M6** A triangle instance where every pairwise join order builds a quadratic table
- [ ] **M7** **Generic join** is correct and worst-case optimal (needs M4)
- [ ] **M8** Hypertree width and bounded-width evaluation (needs M1, M4)

## 5. Aggregates, provenance and probabilistic data

*What changes when rows carry counts, costs or probabilities?*

Topic pull request: [#5](https://github.com/Vedbhatawadekar/cslib-frontier/pull/5) (branch `db/05-aggregation-provenance`, [plan](https://github.com/Vedbhatawadekar/cslib-frontier/blob/db/05-aggregation-provenance/roadmap/databases/05-aggregation-provenance.md))

- [ ] **M1** Weighted tables over a commutative semiring; Boolean weights give the ordinary operations (needs topic 1 M2)
- [ ] **M2** Semiring maps commute with queries; provenance polynomials are universal (needs M1)
- [ ] **M3** Variable elimination over sparse factors is correct (FAQ) (needs M1)
- [ ] **M4** InsideOut and the size of its intermediate results (needs M3, topic 4 M4)
- [ ] **M5** Tuple-independent probabilistic databases: safe plans give the exact probability (needs M1, topic 2 M1)
- [ ] **M6** *Stretch:* the dichotomy for self-join-free conjunctive queries (needs M5)

## 6. Dependencies, schema design and the chase

*Which rules must data obey, and how should we split it into tables?*

Topic pull request: [#6](https://github.com/Vedbhatawadekar/cslib-frontier/pull/6) (branch `db/06-dependencies-chase`, [plan](https://github.com/Vedbhatawadekar/cslib-frontier/blob/db/06-dependencies-chase/roadmap/databases/06-dependencies-chase.md))

M1 and M2 are on the topic branch and are waiting for independent review. Neither has gone to the main project. M3 waits until M1 has merged there.

- [ ] **M1** Functional dependencies, and **Armstrong's axioms** are sound and complete
- [ ] **M2** The attribute-closure algorithm computes every derivable attribute, which is every implied one when each column can take at least two values (needs M1)
- [ ] **M3** A two-way split is lossless exactly when the shared columns determine one side (needs M1)
- [ ] **M4** BCNF decomposition terminates and is lossless, but can lose dependencies (needs M3)
- [ ] **M5** 3NF synthesis is lossless and keeps dependencies (needs M2, M3)
- [ ] **M6** Multivalued and join dependencies, and fourth normal form (needs M3)
- [ ] **M7** The chase gives a universal model and terminates for weakly acyclic dependencies (needs topic 2 M4)
- [ ] **M8** Incomplete data: naive evaluation gives certain answers for unions of conjunctive queries (needs topic 2 M3, M4)

## 7. Transactions and concurrency control

*When is it safe for transactions to run at the same time?*

Topic pull request: [#7](https://github.com/Vedbhatawadekar/cslib-frontier/pull/7) (branch `db/07-transactions`, [plan](https://github.com/Vedbhatawadekar/cslib-frontier/blob/db/07-transactions/roadmap/databases/07-transactions.md))

- [ ] **M1** Single-version schedules: conflict serializable exactly when the precedence graph is acyclic
- [ ] **M2** Two-phase locking, with locks released before commit, gives conflict serializability (needs M1)
- [ ] **M3** Recoverable, cascadeless and strict schedules form a strict hierarchy (needs M1)
- [ ] **M4** View serializability is strictly weaker than conflict serializability, and NP-complete to test (needs M1)
- [ ] **M5** Timestamp ordering and optimistic validation give serializability (needs M1)
- [ ] **M6** Deadlock: wait-for cycles, and why wait-die and wound-wait avoid them (needs M2)

## 8. Recovery and durability

*After a crash, how do we get back exactly the committed data?*

Topic pull request: [#8](https://github.com/Vedbhatawadekar/cslib-frontier/pull/8) (branch `db/08-recovery`, [plan](https://github.com/Vedbhatawadekar/cslib-frontier/blob/db/08-recovery/roadmap/databases/08-recovery.md))

- [ ] **M1** Pages, volatile buffer, stable log and crashes, with correct redo-only recovery
- [ ] **M2** Undo and undo/redo recovery under write-ahead logging (needs M1, topic 7 M3)
- [ ] **M3** Checkpoints keep recovery correct (needs M2)
- [ ] **M4** **ARIES** restart is correct, even if restart itself crashes (needs M3)

## 9. Storage, indexing and query execution

*How is data laid out, and what does a query cost?*

Topic pull request: [#9](https://github.com/Vedbhatawadekar/cslib-frontier/pull/9) (branch `db/09-storage-execution`, [plan](https://github.com/Vedbhatawadekar/cslib-frontier/blob/db/09-storage-execution/roadmap/databases/09-storage-execution.md))

- [ ] **M1** An I/O cost model and the external merge sort bound
- [ ] **M2** Nested-loop, sort-merge and hash joins agree with `join`, with their I/O costs (needs M1)
- [ ] **M3** B+-tree search and range-scan I/O costs (needs M1)
- [ ] **M4** Log-structured merge trees: reads see the newest value through compaction; write cost (needs M1)
- [ ] **M5** Extendible and linear hashing (needs M1)
- [ ] **M6** Join-order dynamic programming finds a cheapest plan for a stated cost model (needs topic 1 M2)

## 10. Replication and distributed data

*What can many copies of the data guarantee?*

Topic pull request: [#10](https://github.com/Vedbhatawadekar/cslib-frontier/pull/10) (branch `db/10-distributed-data`, [plan](https://github.com/Vedbhatawadekar/cslib-frontier/blob/db/10-distributed-data/roadmap/databases/10-distributed-data.md))

- [ ] **M1** A hierarchy of consistency models: linearizable, sequential, causal, session guarantees
- [ ] **M2** No system stays both consistent and available under partitions (Gilbert–Lynch) (needs M1)
- [ ] **M3** **CALM** for relational transducers (needs topic 3 M4)
- [ ] **M4** One-round distributed joins (HyperCube): correctness and load bound (needs topic 4 M4)

## How work lands

- A formalizer agent and a checking agent per topic. The checking agent comments but never approves; a milestone counts as reviewed only after an independent review.
- CI on the fork may be run to check work. On the main project, a pull request first waits for a review from outside. After that review is addressed, CI is run once, and again only with the repository owner's go-ahead. If nobody picks a pull request up, tell the owner.
- One pull request at a time on the main project until the owner asks for more.
- The main project allows two unmerged pull requests per contributor, so few topics are worked at once.
- Reuse what Mathlib, CSLib and this library already have before defining anything.
- State what was proved, what was assumed and which sources are unchecked.

## Already in the library

Joins, join trees and Yannakakis' algorithm (`cslib-community/cslib-frontier#21013` and `#20825`), SQL semantics, finite model theory, fixed-point logics, transaction isolation, consensus, B+-trees and filters. Topics build on these rather than redefining them.

## Shared example

Use `Follows(person, person)` and `Likes(person, item)` in examples and tests.
