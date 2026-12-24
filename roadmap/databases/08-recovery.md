# Databases topic 8: Recovery and durability

**After a crash, how do we get back exactly the committed data?**

## Already in the library

- `Systems/Storage/SingleByteJournal`: recovery of a single-byte transaction journal

## Milestones

Each milestone is one small pull request with a theorem a reader can recognise.

| Milestone | Result | Needs |
|---|---|---|
| M1 | Pages, volatile buffer, stable log and crashes, with correct redo-only recovery | nothing new |
| M2 | Undo and undo/redo recovery under write-ahead logging | M1, topic 7 M3 |
| M3 | Checkpoints keep recovery correct | M2 |
| M4 | **ARIES** restart is correct, even if restart itself crashes | M3 |

New theorems and algorithms for this topic are added as new rows.

## Easy to get wrong

- Say exactly what a crash may lose and which writes are atomic.

## Sources to check

Not yet verified: confirm the statement and locator in the source before citing it.

- Haerder and Reuter (1983)
- Mohan et al. (1992)
