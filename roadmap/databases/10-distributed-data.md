# Databases topic 10: Replication and distributed data

**What can many copies of the data guarantee?**

## Already in the library

- `Computability/Distributed`: Paxos, Raft, PBFT, two- and three-phase commit, CRDTs
- Linearizability and sequential consistency, quorum registers, causal broadcast, snapshots
- A semilattice version of the CALM theorem

## Milestones

Each milestone is one small pull request with a theorem a reader can recognise.

| Milestone | Result | Needs |
|---|---|---|
| M1 | A hierarchy of consistency models: linearizable, sequential, causal, session guarantees | nothing new |
| M2 | No system stays both consistent and available under partitions (Gilbert–Lynch) | M1 |
| M3 | **CALM** for relational transducers | topic 3 M4 |
| M4 | One-round distributed joins (HyperCube): correctness and load bound | topic 4 M4 |

New theorems and algorithms for this topic are added as new rows.

## Easy to get wrong

- Extend the existing protocols and definitions; do not restate them.

## Sources to check

Not yet verified: confirm the statement and locator in the source before citing it.

- Gilbert and Lynch (2002)
- Ameloot, Neven and Van den Bussche (2013)
- Beame, Koutris and Suciu (2014)
