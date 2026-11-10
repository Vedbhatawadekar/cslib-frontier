# Finite relational queries

Import `CslibFrontier.Databases.Relational.Basic` and open `Cslib.Database`.
`Row D S` assigns each attribute in the finite schema `S` a value of its column type `D`.
`Table D S` is a finite set of such rows. Column domains may be infinite or empty.
Decidable equality on attributes and column values makes the finite operations executable.

`join R Q` builds rows on the union of the schemas. Its `mem_join` theorem states the
independent specification: a result row belongs exactly when its two restrictions belong to
the input tables. `semijoin R Q` filters `R` to rows that agree with some row of `Q` on
shared attributes. `join_semijoin_left R Q` proves that this filtering preserves the join.

The [guide chapter](../../../guide/CslibFrontierGuide/Databases.lean) walks through a concrete
example, and the [Operator's Manual](../../../manual/algorithms-and-memory/algorithm-endpoints.md#relational-joins-and-semijoin-reduction)
explains imports, validation, and common schema mistakes. The concrete clients in
[Relational.lean](../../../CslibFrontierTests/Databases/Relational.lean) cover an unmatched row,
an empty result, an empty right table, disjoint schemas, a nullary table over empty domains,
and heterogeneous column types. From the repository root, run:

```bash
lake build --wfail --iofail CslibFrontier.Databases.Relational.Basic CslibFrontierTests.Databases.Relational
```

## Join-tree evaluation

Import `CslibFrontier.Databases.Relational.Yannakakis` for `JoinTree`, an inductive rooted tree
with an explicit separator certificate at each child attachment. `p.Tables` assigns a finite
table to every occurrence. `p.bottomUp` and `p.topDown` perform the two filtering passes;
`p.reduce` composes them, and `p.evaluate (p.reduce d)` computes the final join.
`mem_evaluate_reduce` proves membership equivalent to the independent predicate `p.Satisfies d`.

See the [manual procedure](../../../manual/algorithms-and-memory/algorithm-endpoints.md#evaluate-a-supplied-join-tree)
for the representation and preconditions. The API takes a valid tree as input: it does not
construct one or prove equivalence with a separate graph definition of join trees.

## Source and scope

The typed finite-relation model and restriction-based join follow [Yannakakis1981], Section 2,
p. 83. We use set semantics, not bag or weighted semantics. The pair-enumerating implementation
has no formal running-time or space bound. The existing CSP partition-function API should be
considered before introducing future FAQ abstractions.

[Yannakakis1981]: https://www.vldb.org/dblp/db/conf/vldb/Yannakakis81.html
