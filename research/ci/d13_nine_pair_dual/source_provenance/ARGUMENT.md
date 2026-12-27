# Actual complementary nine-pair propagation and boundary obstruction

Status: source-only, native verification pending. Two new modules and eight public endpoints. No compiler, solver, formatter, native helper, original provider/carrier/decoder, guard or ref action is part of this packet.

## Exact seed and scope

At the same actual fields `E`, even time `t` and physical column `k`, the new seed is

| Field | Time t | Time t+1 |
|---|---:|---:|
| column at k | 9 | 9 |
| inlet at k | 0 | 0 |
| high at k | 1 | 0 |

The accepted original `NinePairPropagation.Seed` instead has inlet pair `(1,1)` and high pair `(0,1)`. Its source, object and theorem are reused unchanged. The new proof does not construct complemented physical fields or assume that a complement preserves the fixed exterior data.

## Direct physical propagation

Write `z` for the source coefficient at `k-1`. The actual even update at `k` gives `9 = 9 + (z+1)%10`. Its existing coefficient bound `z<=18` forces `z=9`. The low-carry recurrence from `k-1` to `k` then gives low zero at `k-1`; the high-carry recurrence gives high one there.

The actual even update at `k-1` has first residue nine, so the next-row coefficient there is at least nine. The next-row inlet at `k` is zero, and its actual low-carry recurrence bounds that coefficient above by nine. Thus the next-row coefficient is nine, its inlet is zero, and its high carry is zero. This is exactly the same new seed one column left.

The one-step theorem retains `t+2<=T`, `k<M`, `origin t+2<=k` and `origin(t+1)+1<=k`. Induction gives the existing precise margin pattern `origin t+d+1<=k` and `origin(t+1)+d<=k` for distance `d`. The segment endpoint only projects this induction.

At the following odd update, the actual source high zero at a nine coefficient forces the high carry one column right to be zero. Both update residues are nine, so the third-row coefficient is eighteen. This conclusion explicitly requires `origin(t+2)<=k`; it is not used in the First228 exclusion.

## Genuine First228 boundary

Reuse the accepted `NinePairBoundary.origin_even_next`: at even `t`, the two source origins agree. The new seed therefore propagates to column `origin t+1` under exactly `origin t+1<=k` and `k<(Q 0).length`.

The same direct physical recurrences force coefficient nine, inlet zero and high one at the actual origin. They also imply that the successor coefficient at that origin is at most nine.

The accepted `FirstCellTransition.checked_first_cell` includes the actual exterior contribution omitted by an interior update at the origin. Under those three actual origin ports, the successor coefficient is

`9 + ((pieces t).U.getD ((pieces t).U.length-1) 0 + 1)%10`.

The unchanged `N76AssemblyMod11.Data.outerBands` contains the following literal even-phase last coefficients:

| t mod 8 | Last outer coefficient | Residue after actual high one | First-cell output |
|---:|---:|---:|---:|
| 0 | 13 | 4 | 13 |
| 2 | 4 | 5 | 14 |
| 4 | 1 | 2 | 11 |
| 6 | 1 | 2 | 11 |

The new finite proof site checks this fixed eight-phase literal table with ordinary kernel `decide`; it has not been invoked. The public output theorem states the necessary set `{11,13,14}`, without a converse, attainability or minimality claim. Every alternative contradicts the preceding upper bound nine. In particular, no assumption that the outer normalization carry is zero is substituted for its real value.

## Public interfaces and qualifications

`NinePairDualPropagation` supplies `step_left`, `propagate_left`, `segment`, `eighteen_after_seed`, and `step_left_with_eighteen` on arbitrary actual `Fields.Laws`. `NinePairDualBoundary` supplies the real outer residue table, the actual origin output theorem, and the First228 no-seed theorem.

The last theorem has exactly the full original `First228 Q`, even-time, lower-origin-margin and upper-width premises. It adds no third-time origin requirement, fixed origin, hidden time period, selected bulk, or complemented law contract. It is not an original196 attachment and does not identify a normalized diagnostic array with physical fields. That conversion remains a separate consumer obligation.

The current source/API review will be independent. All new proof terms and their imported axiom sets still require native verification. Existing accepted suppliers are reused by their exact source/object identities; no accepted proof is repeated.
