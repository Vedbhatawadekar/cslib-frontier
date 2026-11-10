# Database theory: topics and formalization plan

This plan lists the topics of database theory we intend to formalize, what each one states, and
the order in which to build them. "Upstream" means `cslib-community/cslib-frontier` at `main`
commit `a80b5221e6` (2026-12-22). Existing results were found by searching file names,
docstrings and code, not by a build. Search again before starting any topic marked **new**.

## How to read this plan

Each topic has a number, and later topics refer to earlier ones by number. Read Part 0 and
topics 1.1–1.3 first; after that, follow whichever part interests you.

| Status | Meaning |
|---|---|
| **done** | Merged upstream |
| **review** | In an open pull request |
| **reuse** | The main work exists elsewhere in the library; connect to it |
| **new** | Not found in the library |
| **stretch** | Hard or optional; not needed to call its part finished |

```text
Part 0  Tables
  |
Part 1  Queries
  |-- Part 2  Comparing queries
  |-- Part 3  Computing joins ---- Part 4  Weighted queries (FAQ)
  |-- Part 5  Constraints and schema design
  `-- Part 6  Recursion (Datalog)

Part 7  Bridges to SQL, transactions and storage
```

A few topics cross parts. Their "Needs" column says so.

## Part 0: Tables

*What is a table, and what are the basic operations?*

| # | Topic | Statement or content | File | Needs | Status |
|---|---|---|---|---|---|
| 0.1 | Rows and tables | A row assigns a typed value to each column; a table is a finite set of rows | `Relational/Basic` | – | done |
| 0.2 | Projection, join, semijoin | A row is in a join iff its restrictions are in both inputs; semijoins preserve joins | `Relational/Basic` | 0.1 | done |
| 0.3 | Selection, renaming, union, difference | One membership theorem per operation | `Relational/Operations` | 0.1 | new |
| 0.4 | Algebraic laws | Join is commutative and associative; selections and projections can be pushed down | `Relational/Laws` | 0.2, 0.3 | new |
| 0.5 | Database instances | Finitely many relation names, each with a schema and a table; the active domain is finite | `Relational/Instance` | 0.1 | new |

## Part 1: Queries

*What is a query, and which languages can express it?*

| # | Topic | Statement or content | File | Needs | Status |
|---|---|---|---|---|---|
| 1.1 | Conjunctive queries | Syntax (atoms, head variables) and answers, defined by satisfying assignments | `Query/Conjunctive` | 0.5 | new |
| 1.2 | Queries as joins | The answers are the projection of the join of the atoms | `Query/ConjunctiveJoin` | 1.1, 0.2 | new |
| 1.3 | Monotonicity | Adding rows never removes answers, so difference is not a conjunctive query | `Query/Monotone` | 1.1 | new |
| 1.4 | Unions of conjunctive queries | Syntax, answers, monotonicity | `Query/Union` | 1.1 | new |
| 1.5 | Relational algebra | An expression language over Part 0's operations, with evaluation | `Query/Algebra` | 0.3, 0.5 | new |
| 1.6 | Relational calculus | First-order queries; domain independence; active-domain semantics | `Query/Calculus` | 0.5 | reuse: Mathlib first-order logic |
| 1.7 | **Codd's theorem** | Algebra, domain-independent calculus and active-domain calculus are equally expressive | `Query/Codd` | 1.5, 1.6 | new |
| 1.8 | Limits of the algebra | Transitive closure is not expressible in relational algebra | `Query/Inexpressible` | 1.7 | reuse: first-order locality |

## Part 2: Comparing queries

*When do two queries always give the same, or fewer, answers?*

| # | Topic | Statement or content | File | Needs | Status |
|---|---|---|---|---|---|
| 2.1 | Query homomorphisms | Definition, composition, canonical database of a query | `Containment/Homomorphism` | 1.1 | new |
| 2.2 | **Chandra–Merlin** | `Q₁ ⊆ Q₂` iff there is a homomorphism from `Q₂` to `Q₁` | `Containment/ChandraMerlin` | 2.1 | new |
| 2.3 | Unions | A union is contained in another iff each disjunct is contained in some disjunct (Sagiv–Yannakakis) | `Containment/Union` | 2.2, 1.4 | new |
| 2.4 | Minimization | Every query has an equivalent minimal query, unique up to isomorphism | `Containment/Core` | 2.2 | new |
| 2.5 | Complexity | Containment of conjunctive queries is NP-complete | `Containment/NPComplete` | 2.2 | reuse: 3-coloring is NP-complete |
| 2.6 | Undecidability | Containment of relational algebra queries is undecidable | `Containment/Undecidable` | 1.7 | reuse: Trakhtenbrot's theorem |

## Part 3: Computing joins

*How large can a join be, and how do we compute it without waste?*

### 3A. Acyclic queries

| # | Topic | Statement or content | File | Needs | Status |
|---|---|---|---|---|---|
| 3.1 | Join trees | Trees of bags with running intersection | `Relational/JoinTree` | 0.2 | review |
| 3.2 | **Yannakakis' algorithm** | Two semijoin passes, then joins, compute the full join | `Relational/Yannakakis` | 3.1 | review |
| 3.3 | Query hypergraphs | Vertices are variables; edges are atoms | `Join/Hypergraph` | 1.1 | new |
| 3.4 | **GYO reduction** | Ear removal empties the hypergraph iff it has a join tree; it also builds the tree | `Join/GYO` | 3.1, 3.3 | new |
| 3.5 | Local to global consistency | Pairwise consistent tables are always globally consistent iff the schema is acyclic | `Join/Consistency` | 3.2, 3.4 | new |
| 3.6 | Structural characterization | Acyclic iff the primal graph is chordal and every clique lies in an edge | `Join/Chordal` | 3.4 | reuse: chordal graphs |
| 3.7 | Projection and size | Projecting early is correct; intermediate tables are bounded by input and output size | `Join/AcyclicSize` | 3.2, 1.2 | new |

### 3B. Cyclic queries

| # | Topic | Statement or content | File | Needs | Status |
|---|---|---|---|---|---|
| 3.8 | Fractional edge covers | Definition, optimum, triangle example with value `3/2` | `Join/EdgeCover` | 3.3 | new |
| 3.9 | **AGM bound** | The output has at most `∏ N_e ^ x_e` rows for each fractional edge cover `x`, where `N_e` is the size of table `e` | `Join/AGM` | 3.8 | reuse: Shearer's lemma |
| 3.10 | Tightness | Some instances meet the bound up to a factor depending only on the query | `Join/AGMTight` | 3.9 | reuse: linear programming duality |
| 3.11 | Pairwise plans waste work | On some triangle instances every pairwise join order has a quadratic intermediate table | `Join/Triangle` | 3.9 | new |
| 3.12 | **Generic join** | Correctness of joining one variable at a time | `Join/GenericJoin` | 1.2 | new |
| 3.13 | Worst-case optimality | Generic join's search work is within a query-dependent factor of the AGM bound | `Join/GenericJoinCost` | 3.9, 3.12 | new |
| 3.14 | Hypertree widths | Generalized and fractional hypertree width; width one iff acyclic | `Join/Width` | 3.4, 3.8 | reuse: tree decompositions |
| 3.15 | Bounded-width evaluation | Compute each bag, then run Yannakakis | `Join/BoundedWidth` | 3.2, 3.9, 3.14 | new |
| 3.16 | Degree constraints | Entropy bounds using keys and degree information; the PANDA algorithm | `Join/Degree` | 3.9, 5.1 | stretch |

## Part 4: Weighted queries (FAQ)

*What changes when each row carries a count, cost or probability?*

| # | Topic | Statement or content | File | Needs | Status |
|---|---|---|---|---|---|
| 4.1 | Weighted tables | Finitely supported maps from rows to a commutative semiring; join multiplies, projection adds | `Aggregate/Weighted` | 0.2 | new |
| 4.2 | Agreement with sets | Boolean weights give exactly Part 0's operations | `Aggregate/Boolean` | 4.1 | new |
| 4.3 | Changing the semiring | Semiring homomorphisms commute with positive queries | `Aggregate/Map` | 4.1, 1.4 | new |
| 4.4 | Provenance | Polynomial weights determine the answer in every commutative semiring | `Aggregate/Provenance` | 4.3 | new |
| 4.5 | **FAQ over one semiring** | Definition: sum over bound variables of a product of factors | `Aggregate/FAQ` | 4.1, 3.3 | reuse: CSP partition functions |
| 4.6 | Variable elimination | Summing out one variable at a time is correct for sparse factors | `Aggregate/Elimination` | 4.5 | reuse: dense version in `Algorithms/Lean/CSP` |
| 4.7 | **InsideOut** | Elimination with a multiway join and indicator projections is correct | `Aggregate/InsideOut` | 4.6, 3.12 | new |
| 4.8 | Size bound | Each intermediate factor obeys the AGM bound of its step | `Aggregate/InsideOutSize` | 4.7, 3.9 | new |
| 4.9 | Weighted Yannakakis | Upward message passing on a join tree computes the aggregate | `Aggregate/Acyclic` | 4.5, 3.1 | new |
| 4.10 | Several aggregates | Mixed aggregates in a fixed order, and which reorderings are valid | `Aggregate/General` | 4.7 | stretch |
| 4.11 | Incremental maintenance | Delta rules when weights form a ring | `Aggregate/Delta` | 4.1 | stretch |

## Part 5: Constraints and schema design

*Which rules must data obey, and how should we split it into tables?*

### 5A. Functional dependencies and normal forms

| # | Topic | Statement or content | File | Needs | Status |
|---|---|---|---|---|---|
| 5.1 | Functional dependencies | Satisfaction, implication, keys | `Dependency/Functional` | 0.1 | new |
| 5.2 | Attribute closure | The closure algorithm computes all implied attributes | `Dependency/Closure` | 5.1 | reuse: finite fixed points |
| 5.3 | **Armstrong's theorem** | The three inference rules prove exactly the implied dependencies | `Dependency/Armstrong` | 5.2 | new |
| 5.4 | Lossless joins | A two-way split is lossless for all valid tables iff the shared columns determine one side | `Dependency/Lossless` | 5.2, 0.2 | new |
| 5.5 | Minimal covers | Every finite set of dependencies has an equivalent minimal one | `Dependency/Cover` | 5.2 | new |
| 5.6 | **BCNF** | Decomposition terminates and is lossless; it can lose dependencies | `Dependency/BCNF` | 5.4 | new |
| 5.7 | **3NF** | Synthesis is lossless and preserves dependencies | `Dependency/ThirdNF` | 5.4, 5.5 | new |
| 5.8 | Multivalued dependencies | Equivalent to a lossless two-way split; fourth normal form | `Dependency/Multivalued` | 5.4 | new |
| 5.9 | Acyclic join dependencies | Equivalent to a set of multivalued dependencies read off the join tree | `Dependency/Join` | 5.8, 3.1 | new |

### 5B. The chase

| # | Topic | Statement or content | File | Needs | Status |
|---|---|---|---|---|---|
| 5.10 | General dependencies | Tuple-generating and equality-generating dependencies; labelled nulls | `Dependency/General` | 1.1, 2.1 | new |
| 5.11 | **The chase** | A successful finite chase gives a universal model | `Dependency/Chase` | 5.10 | new |
| 5.12 | Termination | The chase terminates for weakly acyclic dependencies | `Dependency/ChaseTermination` | 5.11 | new |
| 5.13 | Uses of the chase | Containment under constraints; certain answers for data exchange | `Dependency/Certain` | 5.11, 2.2 | new |
| 5.14 | Undecidability | Implication for functional and inclusion dependencies together is undecidable | `Dependency/Undecidable` | 5.10 | stretch |

## Part 6: Recursion (Datalog)

*What can we compute if queries may refer to their own answers?*

| # | Topic | Statement or content | File | Needs | Status |
|---|---|---|---|---|---|
| 6.1 | Programs and answers | Rules, input and derived relations, answers as the least model | `Datalog/Basic` | 1.1 | reuse: Horn Datalog programs |
| 6.2 | **Three equal semantics** | Least model, least fixed point and derivation trees agree | `Datalog/Semantics` | 6.1 | reuse: finite fixed points |
| 6.3 | Bottom-up evaluation | Naive evaluation stops after finitely many rounds and is correct | `Datalog/Naive` | 6.2 | new |
| 6.4 | **Semi-naive evaluation** | Using only newly derived rows gives the same result | `Datalog/SemiNaive` | 6.3 | new |
| 6.5 | Expressive power | Transitive closure is in Datalog but not in relational algebra; Datalog is monotone | `Datalog/Expressive` | 6.2, 1.8 | new |
| 6.6 | Data complexity | For a fixed program, evaluation is in P; some program is P-complete | `Datalog/Complexity` | 6.3 | reuse: Horn/LFP complexity |
| 6.7 | Stratified negation | Layer-by-layer meaning does not depend on the chosen layering | `Datalog/Stratified` | 6.2 | new |
| 6.8 | Magic sets | The rewritten program gives the same answers to the goal | `Datalog/MagicSets` | 6.2 | new |
| 6.9 | Containment | Containment of Datalog programs is undecidable | `Datalog/Undecidable` | 6.1 | stretch |
| 6.10 | Weighted Datalog | Fixed points over ordered semirings | `Datalog/Weighted` | 6.2, 4.1 | stretch |

## Part 7: Bridges to existing work

These areas already have substantial developments. Connect to them; do not define them again.

| # | Topic | Connection to prove or document | Existing home | Needs |
|---|---|---|---|---|
| 7.1 | SQL | A NULL-free select-from-where fragment agrees with weighted tables over `ℕ` | `Languages/SQL` | 4.1, 1.2 |
| 7.2 | Constraint satisfaction | Satisfying a CSP is answering a Boolean conjunctive query | `Logics/Propositional/CSP` | 1.1 |
| 7.3 | Transactions | Link isolation levels, snapshot isolation and two-phase locking from the README | `Computability/Distributed/Transactions` | – |
| 7.4 | Storage and indexes | Link B-trees, B+-trees and external-memory scans; later, charge join algorithms for I/O | `DataStructure/BTree`, `Computability/ExternalMemory` | – |

## Build order

Each milestone ends with a theorem people recognize and a guide section that explains it.
A milestone may take several pull requests; each should be useful by itself.

| Milestone | Topics | What a reader can then do |
|---|---|---|
| **M1. Acyclic joins** | 3.1, 3.2 | Evaluate a join along a supplied tree |
| **M2. Queries** | 0.3, 0.5, 1.1–1.4 | State a query and reason about its answers |
| **M3. Containment** | 2.1–2.4 | Prove that two queries are equivalent |
| **M4. Finding join trees** | 3.3–3.5 | Test acyclicity and obtain the tree |
| **M5. Output bounds** | 3.8, 3.9, 3.11 | Bound the size of any join, including the triangle |
| **M6. Optimal joins** | 3.12, 3.13 | Compute cyclic joins within the bound |
| **M7. FAQ** | 4.1, 4.2, 4.5–4.9 | Evaluate counts, minima and sums over joins |
| **M8. Schema design** | 5.1–5.7 | Check keys and normalize a schema |
| **M9. Datalog** | 6.1–6.5, with 1.5–1.8 | Write and evaluate recursive queries |
| **M10. Deeper theory** | Everything else that is not stretch | – |

M1–M7 are the main line toward FAQ. M8 needs only Part 0, so another contributor can work on it
at any time.

## Design decisions to settle first

1. **Values in queries.** Tables keep a type for each column. In a query, one variable can appear
   in columns with different types, and homomorphisms move values between variables, so typed
   queries would need casts everywhere. Recommendation: use one value type for the whole
   database from 1.1 onward, as the special case `D := fun _ => Val` of `Row` and `Table`.
2. **Repeated relations.** Index atoms by occurrence, so `Follows(x,y), Follows(y,z)` has two
   atoms over one relation. Join trees already index tables this way.
3. **Schema equality.** `S ∪ T` and `T ∪ S` are equal but not the same type. State laws through
   membership or an explicit reindexing, not through casts.
4. **Correctness and cost.** Correctness goes in one file and cost in another. A cost theorem
   names what it counts; a count of search steps is not a running time.

## Details that are easy to get wrong

- **2.2** quantifies over all databases, so the value type must be large enough to hold the
  query's variables. Over a one-element type the theorem is false.
- **2.4** gives uniqueness up to isomorphism, not equality.
- **3.9** follows from the library's Shearer lemma for rational covers by clearing denominators.
  Real covers need a further argument. Empty tables with exponent zero need care.
- **4.7** needs indicator projections, which record only whether a weight is nonzero. A plain
  weighted projection would multiply weights twice. With zero divisors or cancellation, a zero
  sum does not mean that no row exists.
- **5.3** needs at least two values in every column for completeness.
- **5.11** and **5.13** quantify over finite or over all databases. The two can differ, so each
  statement must say which it means.
- **6.1** needs care: the existing Horn programs decide whether a sentence holds. Datalog queries
  return a table, so an output relation has to be added.

## Template for each topic

1. **Question.** One plain sentence at the top of the module docstring.
2. **Specification.** Say what the answer means, without mentioning an algorithm.
3. **Small example.** Use the shared tables below, checked by `decide` where practical.
4. **Main theorem.** One per file, with a docstring that restates it in words.
5. **Limits.** Say what is not proved, especially about running time.

A topic is finished when it has the theorem with no `sorry`, an example in
`CslibFrontierTests/Databases/`, a checked source citation or a statement that the formulation is our own,
and an entry in the README's reading map. Each milestone also adds a section to the guide.

**Shared example.** Use `Follows(person, person)` and `Likes(person, item)` throughout:

- acyclic: `Follows(x,y), Likes(y,z)`, items liked by people that `x` follows;
- cyclic: `Follows(x,y), Follows(y,z), Follows(z,x)`, the triangle;
- weighted: count the triangles;
- recursive: everyone reachable from `x` through `Follows`.

## Sources to check

Confirm the statement and locator in each source before citing it in Lean.

- General: Abiteboul, Hull and Vianu, *Foundations of Databases*.
- Part 2: Chandra and Merlin (1977); Sagiv and Yannakakis (1980).
- Part 3: Yannakakis (1981); Beeri, Fagin, Maier and Yannakakis (1983); Atserias, Grohe and Marx
  (2008); Ngo, Porat, Ré and Rudra (2012).
- Part 4: Green, Karvounarakis and Tannen (2007); Abo Khamis, Ngo and Rudra (2016).
- Part 5: Armstrong (1974); Fagin, Kolaitis, Miller and Popa (2005).
- Part 6: Abiteboul, Hull and Vianu, Part D.
