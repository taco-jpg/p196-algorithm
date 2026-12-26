# SAME-parent first bit zero

Status: SOURCE_ONLY_NATIVE_PENDING. This is a separate two-endpoint module. The first c18 module remains byte-for-byte unchanged.

## Public conclusions

The first endpoint retains k ≥ 4, Canonical (orbit 196 k) d W, W ≥ 5, 和 the exact current prefix [10,13,15,z] with z=0 or z=9. It proves False. The second retains the SAME canonical row, time/width bounds, four affine coefficients [10,4+9*u,6+9*v,9*w], bit bounds u/v/w ≤ 1 和 w ≤ v. It concludes u=0.

No global first-hit selector or conclusion about another R82 branch is added. No R82 source is imported or edited.

## Three forced nongrowing inverse steps

All coefficients below belong to actual canonical original196 rows supplied by the private actual_predecessor transport. Every one of the first three inverse edges is proved nongrowing before its predecessor width is identified with W.

| Actual time | z=0 branch prefix | z=9 branch prefix | Why a growing incoming edge is impossible |
|---|---|---|---|
| k | [10,13,15,0] | [10,13,15,9] | Growing outer10 has predecessor outer9, lower1=0 和 reflected1=1; the second output is at most9. |
| k-1 | [5,6,17,9] | [5,6,17,14] | Growing outer5 has predecessor outer14. Second output6 forces its second coefficient1 or10, so the third output is at most11. |
| k-2 | [2,13,8,4] | [2,13,8,7] | Growing outer2 has predecessor outer11, hence second output at most11. |
| k-3 | [1,6,14,1] | [1,6,14,3] | Neither incoming clock can emit this prefix, as detailed below. |

For a nongrowing edge, each private NgCell retains the actual coefficient x, lower inlet lo, reflected inlet hi, lower outlet a, reflected next cut b, 和 output y. Its complete equations are:
- x ≤ 18, a ≤ 1, b ≤ 1;
- a=(x+lo)/10, hi=(x+b)/10;
- y+10*(a+hi)=2*x+lo+b.

These are taken directly from the accepted Foundation carry transition 和 next_column_no_overflow. Fourteen small private arithmetic lemmas isolate the required individual cells. No independent bit is substituted for an actual carry. No scalar census was run for this continuation.

The corresponding lower/upper cut signatures through the fourth coefficient are:

| Predecessor prefix | Lower cuts c0..c4 | Reflected cuts h0..h4 |
|---|---|---|
| [5,6,17,9] | [0,0,0,1,1] | [0,0,1,1,1] |
| [5,6,17,14] | [0,0,0,1,1] | [0,0,1,1,0] |
| [2,13,8,4] | [0,0,1,0,0] | [0,1,0,0,1] |
| [2,13,8,7] | [0,0,1,0,0] | [0,1,0,0,0] |
| [1,6,14,1] | [0,0,0,1,0] | [0,0,1,0,1] |
| [1,6,14,3] | [0,0,0,1,0] | [0,0,1,0,0] |

Each listed reflected cut means carry p (L-i) on that exact predecessor. The proof transports the actual row; it does not identify unrelated inverse witnesses.

## Final image obstruction

A nongrowing admissible predecessor cannot emit outer1: its positive outer coefficient, actual zero terminal carry, 和 the exact first-cell equations contradict that output.

A growing predecessor of [1,6,14,z] has outer10 和 lower carry1=1. The second output6 forces either old second5 with lower carry2=0, or old second14 with lower carry2=1. The third output14 then gives the correlated alternative:
(old third=9 ∧ the SAME reflected carry at cut3=0) OR old third=18.

The correlation is essential. Third9 contributes reflected digit9, because its inlet is0. Third18 contributes8 or9, because that inlet is an actual binary carry. Thus the delayed reflected contribution to the fourth output is at least8 in every arm. The other contribution is a remainder and is nonnegative, so the fourth output cannot be1 or3.

## Canonical/time/width transport

The private actual_predecessor takes the supplied canonical row at time k>0. Canonical existence supplies the actual previous integer, representation_next supplies its next digits, decimalLength_of_canonical identifies the output width, 和 value_injective identifies the finite physical columns with the supplied row.

Current width W≥5 gives previous width L≥4 because nextWidth≤L+1. In the first three edges the newly proved zero carry gives nextWidth=L, hence L=W. The fourth edge may use either clock; the existing width bound still ensures all four tested columns fit.

Exact time identities (k-1)-1=k-2 和 (k-2)-1=k-3 are written in Lean. The hypothesis k≥4 ensures the row at k-3 has an actual predecessor. No extra time or width is silently assumed.

## Affine parent consumer

The imported unchanged c18 endpoint first gives u≤v on the SAME supplied row. If u were nonzero, u≤1 gives u=1; v≤1 then gives v=1. The retained w≤1 gives w=0 or1, so the exact affine prefix becomes one of the two excluded prefixes. Therefore u=0.

For the existing R82 late ordinary arm, substitute k=t-17, d=a, current width=W-1. Its original110≤t gives k≥4. Accepted original196 width bounds on that same canonical a give W-1≥26, hence the required5. All original witness rows, widths, low/high cuts, digit transitions, H bounds 和 the alternative R82 branch remain in the surrounding result. This packet supplies a further conjunction; it does not replace that record.

## Dependency and verification status

Imports are precisely Foundation 和 TenThirteenSixZeroPrefixImageObstruction. The first module must complete its native stages before this module is compiled in the proposed two-module cohort. No accepted dependency is reexecuted by this source packet.

There are two full imported-type audit examples 和 two fully qualified axiom queries, in public declaration order. Complete trimmed types match literally, with ten 和 seventeen explicit arguments. This author packet records source structure/readbacks, not native acceptance. Genuine independent source review is R134-owned; original native verification is root-owned. No remote branch/ref mutation, original endpoint request, artifact acquisition, or native process occurred.
