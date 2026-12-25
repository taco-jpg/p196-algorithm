# Three correlated earlier histories for the second C5 branch

Status: SOURCE ONLY; canonical compilation, official replay 和 axiom audit remain pending.

The [complete excluded Lean source](Terminal43C5SecondEarlier.lean.txt) proves a necessary correlated restriction under original `capsB`. It is a new module, `Terminal43C5SecondEarlier`, importing the unchanged earlier module `Terminal48C5SecondEarlier`.

## Exact result

Fix the same original rows 和 an independent offset `b=0`, `b=80`, or `b=160`. Assume width at least7 和 actual row43's first six coefficients `[11,10,6,8,15,8]`. Exactly one of the following necessary alternatives is asserted as a disjunction; existence or sufficiency is not asserted.

| Actual row40 first six | Actual row39 first six | Actual H39(6) |
|---|---|---|
| [2,0,7,3,14,12] | [10,9,13,1,7,6] | 0 |
| [2,0,7,12,5,3] | [10,9,13,5,12,11] | 0 |
| [2,0,7,12,5,12] | [10,9,13,5,12,15] | 1 |

All row numbers mean `b+s`. Each high carry is computed from that same original row, its actual omitted suffix, 和 its original scalar carry. The second public endpoint replaces the explicit width premise by the actual C5 prefix `row48.take5=[7,3,14,10,5]`, using the existing width-seven consequence. It retains the actual second-profile43 premise.

## Shared predecessors

The earlier second-profile theorem fixes the same row40 first three as `[2,0,7]`, fourth in `{3,12}`, fifth in `{5,14}`, 和 sixth in `{3,12}`. The common ZeroSeven theorem supplies the same row39 prefix `[10,9,13]` with H39(3)=0 和 row38 prefix `[6,3,9]` with H38(3)=1.

The stationary39 edge keeps the following four paired fourth/fifth choices:

| Row40 fourth/fifth | Same row39 fourth/fifth |
|---|---|
| (3,5) | (1,2) |
| (3,14) | (1,7) |
| (12,5) | (5,12) |
| (12,14) | (5,17) |

The stationary38 edge forces its own fourth to11 when row39's fourth is1, 和 to15 when row39's fourth is5.

## Correlated eliminations

For row40's pair(3,5), the same39 edge forces row39's sixth at least11. The same38 edge with fourth11 和 target fifth2 bounds that sixth by10. The latter proof retains both possible row38 fifth values0 和9, including the actual inward carry1 in the9 branch.

For row40's pair(3,14), a sixth40 value3 would force sixth39=1. The same38 edge forces its own fifth to5 or14 和 gives sixth39 at least4. Therefore sixth40=12; its same39 predecessor has sixth6 和 actual H39(6)=0.

For row40's pair(12,14), the same39 fifth would be17, whereas the same38 fourth15 bounds its target fifth by15. This removes that whole pair.

For the surviving pair(12,5), the same39 edge gives sixth40=3 paired with sixth39=11/H39(6)=0, or sixth40=12 paired with sixth39=15/H39(6)=1.

## Scope 和 provenance

The proof uses explicit bounded quotient bits 和 symbolic arithmetic, plus the existing actual-prefix theorem. It performs no new enumeration, propagation, solver query or kernel replay. The original common H39(3)=0 is preserved; no nine-tail contradiction is inferred from it. The source does not exclude the whole C5 branch or assert an original196 orbit-entry bridge. Source-reviewed pending dependencies remain pending.

The registry preview has one new module, one group, 和 two endpoints. Fixed31 和 all previously frozen canonical cohorts remain unchanged.
