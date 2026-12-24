# Databases topic 5: Aggregates, provenance and probabilistic data

**What changes when rows carry counts, costs or probabilities?**

## Already in the library

- SQL bag semantics (`Languages/SQL`)
- CSP partition functions (`Logics/Propositional/CSP/PartitionFunction`)
- Variable elimination on the Word-RAM (`Algorithms/WordRAM/VariableElimination`)

## Milestones

Each milestone is one small pull request with a theorem a reader can recognise.

| Milestone | Result | Needs |
|---|---|---|
| M1 | Weighted tables over a commutative semiring; Boolean weights give the ordinary operations | topic 1 M2 |
| M2 | Semiring maps commute with queries; provenance polynomials are universal | M1 |
| M3 | Variable elimination over sparse factors is correct (FAQ) | M1 |
| M4 | InsideOut and the size of its intermediate results | M3, topic 4 M4 |
| M5 | Tuple-independent probabilistic databases: safe plans give the exact probability | M1, topic 2 M1 |
| M6 | *Stretch:* the dichotomy for self-join-free conjunctive queries | M5 |

New theorems and algorithms for this topic are added as new rows.

## Easy to get wrong

- A plain weighted projection used as a filter multiplies weights twice; InsideOut needs indicator projections.
- With zero divisors or cancellation, a zero sum does not mean that no row exists.

## Sources to check

Not yet verified: confirm the statement and locator in the source before citing it.

- Green, Karvounarakis and Tannen (2007)
- Abo Khamis, Ngo and Rudra (2016)
- Dalvi and Suciu (2012)
