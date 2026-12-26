# Late phase53 carry masks

Status: computational saved-edge result 和 complete Lean source, all 17 new modules NOT_INVOKED. No new cap or original-N12 exclusion is claimed.

## Exact result

The frozen filter ran once in 121 ms against the saved phase53–65 subgraph. Ordinary saved-edge continuity reproduces the earlier 21-row projection, with 49 adjacent carry pairs. Clock-one compatibility leaves 20 rows/48 pairs. Clock-one plus three-row compatibility leaves 18 rows/39 pairs.

The three removed rows are [12,10,2,6], [12,10,4,9], 和 [12,14,12,14]. The pair restriction additionally removes c53=0 for [12,10,2,2], [12,10,6,12], 和 [12,14,12,6]. Every comparison uses the same retained55=[7,6],56=[14,12],57second∈{2,7,9} profiles.

| Actual Q53.take4 | Allowed (c53,c54) | Mask |
|---|---|---:|
| `[12,10,2,2]` | `[1,0], [1,1]` | 12 |
| `[12,10,2,4]` | `[1,0]` | 4 |
| `[12,10,2,7]` | `[0,0], [0,1]` | 3 |
| `[12,10,2,9]` | `[0,0], [0,1], [1,0]` | 7 |
| `[12,10,5,6]` | `[0,0], [0,1]` | 3 |
| `[12,10,5,13]` | `[1,0], [1,1]` | 12 |
| `[12,10,6,12]` | `[1,0], [1,1]` | 12 |
| `[12,10,7,4]` | `[0,0], [0,1]` | 3 |
| `[12,10,7,6]` | `[0,0], [0,1], [1,0], [1,1]` | 15 |
| `[12,10,7,8]` | `[1,0], [1,1]` | 12 |
| `[12,10,7,9]` | `[0,0], [0,1]` | 3 |
| `[12,14,10,11]` | `[0,0], [0,1]` | 3 |
| `[12,14,11,7]` | `[1,0], [1,1]` | 12 |
| `[12,14,12,6]` | `[1,0], [1,1]` | 12 |
| `[12,14,12,8]` | `[1,0], [1,1]` | 12 |
| `[12,14,12,9]` | `[0,0]` | 1 |
| `[12,14,12,11]` | `[0,0], [0,1], [1,0], [1,1]` | 15 |
| `[12,14,12,15]` | `[1,0], [1,1]` | 12 |

Mask bit2*c53+c54 records a complete adjacent pair. The second carry belongs to the SAME phase54 row reached by the original saved edge. Each backward state preserves the row index, source carry, next carry, exact edge index, 和 the complete compatible continuation.

## Terminal qualification

The only saved phase65 row is [5]. Both inward bits are admitted at this terminal row. There is no outgoing phase65 edge in the input, no scalar-endpoint substitution, 和 no claim about phase66. The clock-one64 condition subsequently leaves only the pair c64=0,c65=1 for saved row64=[15,9]; this is a derived restriction, not an initial terminal assumption.

## Lean certificate organization

Terminal53LateCarryMaskSupport defines the exact guards 和 backward necessity checks. The data module contains all 13 saved row families and 12 exact adjacent-carry tables. Twelve stage modules split the source rows into 139 pieces of at most eight rows; each piece supplies one forward coverage obligation 和 one backward necessity obligation, for 278 closed kernel obligations.

The abstract mask_of_late_trace theorem composes all12 actual partial edges. It first obtains membership in every retained family, then propagates necessity backward from the final64 check. Its carry arguments remain shared at all adjoining stages.

Terminal53LateCarryMaskActual supplies caps_late53_carry_pair_mask. It takes capsB, b∈{0,80,160}, width≥4, actual phase53 membership in the complete86-row family, 和 the three explicit middle profiles. It derives each head constraint from the retained caps_head_domain theorem. The conclusion is membership of actual Q53.take4++[H53(4),H54(4)] in the exact39-element mask53 table.

## Late transport extension

TwoStepCarryTaggedLateTransport imports the unchanged original twoStepClaim. Its new public theorem caps_two_step_tagged_tree_forward_mem77 retains the complete original actual proof, replacing only the normalized source bound51 by77 和 the two ordinary edge calls by the existing caps_window_partial_edge78 API. All predicates, intermediate rows, three actual carries, 和 tree soundness remain unchanged. The pending773 source is byte-exact and receives no edit or invocation.

## Scope and parent join

Only the saved late edges were filtered; no transition model or old selector was rerun. No four-row suffix mode was evaluated. Root reports that joining these39 pairs to its retained prefix-four-row graph and all653 earlier contexts leaves the current156 roots/31 triples unchanged; this separate join is parent-owned.

The source/API packet preserves the original uninvoked actual draft, its one-region inverse, the whole late-transport inverse, the pre-execution boundary, the sole execution receipt, 和 the source metadata recovery history. Static checks validate source identities, all495 declarations, literal rows, carry tables 和 partitions. They do not establish successful Lean compilation.
