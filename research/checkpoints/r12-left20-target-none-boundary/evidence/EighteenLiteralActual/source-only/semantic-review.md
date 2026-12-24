# Conditional eighteen-tail physical consumer

Status: source-only, unelaborated. Native invocations:0. Finite trajectory scans:0. Source SHA256: `37bd1d68e98d533cb05255094b6131eb7425bc47b2802be8182bfead74830bfc`.

## Statements 和 actual argument

`NeutralNineBoundaryClock.EighteenLiteral.no_literal_row_of_empty` assumes the exact complete-domain statement `EighteenLiteral.survivors = []`, actual `LeftCaps228 P`, 和 width20 for each original row. It concludes for every `t < 228` 和 arbitrary natural coefficients `a,b`:

`P t != [a,b] ++ List.replicate 18 9`.

If such an equality held, the original accepted source bound gives `a <= 18` 和 `b <= 18`. The accepted physical trajectory theorem gives the original predicate `originalFollows 228 (t%76) (P (t%228)) = true`. Since `t < 228`, this is the same original row `P t`, with no reset at76. The conditional finite-domain extraction gives that identical predicate equal tofalse. The contradiction excludes the literal row.

`NeutralNineBoundaryClock.EighteenLiteral.tail_at_most_seventeen_of_empty` assumes both exact empty-survivor statements, one for nineteen tails 和 one for eighteen tails. It reuses accepted `NineteenLiteral.tail_at_most_eighteen_of_empty` without reproving the prior bound. If the actual tail length were18, accepted `tailNines_decompose` gives either an all-nine row or `P t = A ++ [x] ++ replicate 18 9`. The all-nine branch contradicts width20. In the latter branch width20 forces `A.length = 1`, so `A = [a]`, 和 the preceding literal-row theorem excludes the exact same `[a,x] ++ replicate 18 9` row. Therefore the tail is at most17.

## Dependency reuse

The private `physical_follows` declaration is an exact name binding to the accepted wrapper `NeutralNineBoundaryClock.NineteenLiteral.physical_follows` in module `P196.NeutralNineBoundaryClock.NineteenLiteral.Actual`. Its source hash is `d177be8ba5e14b2854f47da7a7bc13f0d9d39e9746a4a38b9b986e3df5b67fa0`, accepted at source commit `8de146372a0bdedcb4528087f7d92e80eec42ac0`, CI run51648398273. No transition, guard, carry normalization, or acceptance predicate is reimplemented.

The eighteen-tail Domain remains pending at hash `c46e9792db65d2a9a8e36261acdc42b11cc6dff93a3061194a352485b40ce076`. The draft imports no finite Certificate. Its conditional premise is distinct from a checked numerical conclusion.

`source-closure.json` contains122 P196 modules:120 exact accepted source hashes plus pending eighteen-tail Domain 和 new Actual. `registry-fragment.json` owns only Actual 和 its two public endpoints; it has not been installed in an active registry.

## Scope audit

- Actual row indices remain modulo228; only the exterior frame phase is modulo76.
- The horizon remains the original228 accepted edges.
- Both coefficients may equal9. Their bounds come from original source acceptance.
- Neither theorem assumes an odd same-carry clock, a charge filter, guessed boundary ports, or period76 equality of physical words.
- Neither theorem supplies cap existence, a projected-cycle converse, or membership of196 in a cap construction.
- Complete-domain emptiness remains explicit. The draft contains no numerical certificate or experiment.
- Static inspection found no `sorry`, `admit`, or `sorryAx`; compilation, official replay, 和 axiom audit remain pending.

Frozen eighteen-tail Domain/Certificate hashes remain unchanged. The nineteen-tail active gate 和 previously frozen Total draft/reviews were not modified. No extra predecessor-prefix theorem was added to this physical exclusion module.
