# Original-P196 inactive-tail clause correspondence

Status: source assessment for a future constructor. The current original36
packet and query are unchanged. InactiveTail has actual first official 1/14
acceptance; InactiveTailNativeWitness still requires its first new-module
compilation, official replay and five endpoint audits.

## Exact original variables

The retained learner source has SHA256
`63c6e036fcb0242bc5f689f0632e91e45f73ed12070fb3223c76e1117f84c4df`.
Its `d(q, s, r)` is the native ID key `('d', q, s, r)`, and `e(q, z)` is
`('e', q, z)`. All original transition rows have their original one-hot
constraints. The final state is an eleven-slot vector, not one unqualified
Boolean `F(q)`: slot 0 represents no center, and slot z>0 represents native
center digit z-1, corresponding to Lean center `some (2*(z-1))`.

The accepted BooleanAssignment source (blob
`a30dc9e1fb58f9a92b7213fb7b0a8aeea59d24ad`) defines
`booleanOfDFA.d q s r := decide (M.step q s.val = r)` and
`booleanOfDFA.f q z := M.final q (decodeCenter z)`.

## Minimal additional clauses

Reuse the existing cutoff bit with key `('P196AnchoredReachableCutoffV1', q)`
for q=20,...,N-1. Its semantic assignment remains `A(q) := q < K`, with the
same unknown cutoff 20 <= K <= N. Add exactly:

* `A(q) OR d(q, s, 0)` for each free q and each s=0,...,18.
* `A(q) OR NOT e(q, z)` for each free q and each z=0,...,10.

The first family is `inactive_tail_transition_clause`; original DFA.start
is state 0. The second is `inactive_tail_final_clause` instantiated at the
exact decoded center slot. The existing one-hot rows then force every
inactive valid-letter transition destination other than 0 false. No extra
clauses for those destinations are necessary.

This is 30*(N-20) binary clauses, 60*(N-20) literals, and zero new variables.
For a merely illustrative N=36, that is 480 clauses and 960 literals; no
36-state query is changed or authorized by this bookkeeping. K=N remains
allowed, and in that case every added clause is satisfied by its active
literal. No additional restriction is placed on active rows.

For a later implementation, insert after the original closure and safety
blocks, require that every referenced d/e/cutoff atom already exists, and
check that the native ID upper bound does not change. Retain both original
ordering blocks and all original candidate checkers. This document emits
no clauses and invokes no adapter, solver, query or proof process.

## What preserves the original witnesses

InactiveTail preserves valid-letter runs from the active prefix, original
Admissible/foldPrefix acceptance, Closed, Safe, the actual196 seed, native
anchors, ReachableNormal at the same K, and the existing prefixSeen
assignment. It deliberately does not assert language equality for arbitrary
raw Nat-letter words.

The separately reviewed NativeWitness source restricts an existing native
Rc/X witness to pairs of active DFA coordinates, and masks an existing
four-state safety witness outside the same active prefix. Its obligations
retain all 45 native source indices and all 11 finishing slots. In
particular, output letters and optional finishing letters are proved <19,
so every path used in the native closure transport stays within the
valid-letter preservation theorem. The checker predicate is the unchanged
checkSafetyRows, with the original pairAllowed, monitorStep, badTerminal
and final-slot conventions.

After actual NativeWitness acceptance, these results support constructing
the exact old full-closure and safety witnesses for the reset DFA. Existing
accepted source-union and incoming-profile normalizations may then be
applied to those witnesses without changing the DFA or its tail rows.

## Boundary still requiring a concrete constructor review

The theorem premises are original semantic predicates, not arbitrary
numeric CNF assignments. The module proves neither DIMACS variable-map
identity nor an end-to-end equivalence for a particular emitted file.
A future constructor must separately bind the two exact atom families,
the actual cutoff key, the original source/object proof receipts, the
unchanged full native encoding and original checks, and exact clause/count
records. This source assessment does not promote a solver verdict or a
pending proof into an invariant-existence claim.
