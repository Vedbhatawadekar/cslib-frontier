# Roadmap: Databases

The database theory and database systems directions this program aims to cover.
Milestones for each topic are in the topic's own file on its branch, under `roadmap/databases/`.
Progress and pull requests are tracked in the program's list, not here.

## 1. Relational model and algebra

- **What is a table, and what can we do with tables?**
  5 milestones, on branch `db/01-relational-algebra`.

## 2. Conjunctive queries and containment

- **When does one query always return a subset of another's answers?**
  7 milestones, on branch `db/02-conjunctive-queries`.

## 3. Query languages, expressive power and Datalog

- **Which questions can each query language ask?**
  7 milestones, on branch `db/03-expressiveness-datalog`.

## 4. Join algorithms

- **How large can a join be, and how do we compute it without waste?**
  8 milestones, on branch `db/04-join-algorithms`.

## 5. Aggregates, provenance and probabilistic data

- **What changes when rows carry counts, costs or probabilities?**
  6 milestones, on branch `db/05-aggregation-provenance`.

## 6. Dependencies, schema design and the chase

- **Which rules must data obey, and how should we split it into tables?**
  8 milestones, on branch `db/06-dependencies-chase`.

## 7. Transactions and concurrency control

- **When is it safe for transactions to run at the same time?**
  6 milestones, on branch `db/07-transactions`.

## 8. Recovery and durability

- **After a crash, how do we get back exactly the committed data?**
  4 milestones, on branch `db/08-recovery`.

## 9. Storage, indexing and query execution

- **How is data laid out, and what does a query cost?**
  6 milestones, on branch `db/09-storage-execution`.

## 10. Replication and distributed data

- **What can many copies of the data guarantee?**
  4 milestones, on branch `db/10-distributed-data`.

## How work lands

- Each topic has one long-lived draft pull request that collects its work and stays open until the topic is done.
- Each milestone also goes to the main project as its own small pull request with independent review.
- Reuse what Mathlib, CSLib and this library already have before defining anything.
- State what was proved, what was assumed and which sources are unchecked.

## Shared example

- Use `Follows(person, person)` and `Likes(person, item)` in examples and tests.
