# Databases topic 1: Relational model and algebra

**What is a table, and what can we do with tables?**

## Already in the library

- `Databases/Relational/Basic`: rows, tables, projection, join, semijoin
- `Databases/Relational/JoinTree` and `Yannakakis`: join trees and acyclic joins
- `Languages/SQL`: bag semantics, `NULL` and three-valued logic (not yet connected to `Databases`)

## Milestones

Each milestone is one small pull request with a theorem a reader can recognise.

| Milestone | Result | Needs |
|---|---|---|
| M1 | Join distributes over union and difference, selection pushes below join, and join and projection are monotone; the other selection laws are plain `Finset` facts | nothing new |
| M2 | Join laws (commutative, associative, unit) and pushing projection through join | M1 |
| M3 | Renaming, database instances and the active domain | M1 |
| M4 | Relational algebra expressions, their evaluation, and that answers stay in the active domain | M3 |
| M5 | On NULL-free select-project-join-union queries, SQL answers without duplicates equal set answers | M4 |

New theorems and algorithms for this topic are added as new rows.

## Before M2 goes to the main project

- Add one lemma per side that moves a reindexing out of a `join` argument. After `join_comm` or
  `join_assoc` this now takes a detour through `project_join`, and project policy fixes such friction
  in the same pull request.
- M1 and M2 each still need an independent review. The agent notes on the pull request do not count.
- M3 waits until M1 has merged: the project allows two unmerged pull requests.

## Easy to get wrong

- `S ∪ T` and `T ∪ S` are equal but not the same type. Relate their tables by `project` along the
  equality, which only reindexes columns (as `join_comm` does), or through membership; never cast.
- Tables keep one type per column.

## Sources to check

Not yet verified: confirm the statement and locator in the source before citing it.

- Abiteboul, Hull and Vianu, *Foundations of Databases* (1995)
