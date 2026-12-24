# Actual two-step obstruction to temporal carry identification

Status: complete excluded Lean certificate; native verification pending.

The saved depth20 graph contains
`[5,3,4,10,12] -> [10,6,9,1,5] -> [1,7,15,10,6]`.
The first edge has one saved trace. The second has two traces agreeing in source, target, terminal carry, all six low carries and the first five high carries, while differing in the innermost high carry.

Both choices occur in genuine ordinary two-step histories:

| Seed | Time1 | Time2 | Widths | Inner high carries at times0,1 |
| --- | --- | --- | --- | --- |
| 10013099434 | 53512130435 | 106915251970 | 11,11,12 | 0,0 |
| 10013299434 | 53512530435 | 106916051970 | 11,11,12 | 0,1 |

The complete five-prefix histories coincide with the saved path. Their low traces are identical: `[0,0,0,0,1,1]` at time0 and `[0,1,0,0,0,0]` at time1. Both high traces start as `[0,0,0,1,1,0]`; at time1 they are respectively `[1,0,0,0,0,0]` and `[1,0,0,0,0,1]`.

Every high coordinate is the actual recursive carry at width minus the index. The inner coordinate is carry at 11-5=6 in BOTH source rows. No independent existential trace is substituted.

## Construction

The two initial symmetric paired words share exterior `[5,3,4,10,12]` and differ only at the even center, 0 or4. Their source digits are respectively `[4,3,4,9,9,0,3,1,0,0,1]` and `[4,3,4,9,9,2,3,1,0,0,1]` in little-endian order. Normalization gives common next prefix `[10,6,9,1,5]` with center2 or10. Its next high-inner carry is consequently0 or1. Both next steps have prefix `[1,7,15,10,6]`.

Exactly these two authored controls were computed once. The four resulting actual edges were matched against the three already saved rows, including their full carry vectors. No predecessor enumeration or graph extension occurred.

## Consequence

The low carry after five columns is already fixed by those five coefficients, as the accepted Foundation theorem carry_congr_upto states. Matching this low carry across rows that already share the intermediate prefix adds no condition.

The corresponding high carry is not determined by this incoming prefix history, widths, growth schedule or low carry traces: the displayed genuine histories agree on all those observations and differ in the high carry. Equating it with the previous time's high carry would reject the second valid history.

This does not realize a local graph cycle, establish occurrence in the196 orbit, or rule out stronger conditions using additional actual-word information. It proves that both duplicate edges survive this particular two-step physical check. The nine residual roots remain unresolved.

## Lean artifact

The single public theorem retains both positive seeds, both literal three-value orbits, all six canonical rows, both five-prefix histories, all low/high port vectors on the two incoming edges, the differing inner carries and explicit adjacent-carry inequality in one common orbit. The imported audit expands every decimal digit function. Closed arithmetic uses ordinary decide; the private canonical helper follows the accepted Foundation-only pattern.
