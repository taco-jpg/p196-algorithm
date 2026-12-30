# Original A2 third-prior exclusion

Status: complete source; full independent source/math/API review is being recorded. Native compilation, endpoint audit 和 canonical replay remain pending.

## Original scope

Both public endpoints assume only original caps, independent b0/80/160, actual31.take5=[8,10,10,9,13], actual27.take5=[14,13,6,4,6] 和 actual25.take5=[8,12,10,1,6].

The first excludes actual21.take5=[9,5,17,11,12]. The second retains these paired necessary histories:

| Actual22.take5 | Actual21.take5 | Actual H21(5) |
|---|---|---|
| [18,11,6,13,5] | [9,5,13,6,2] | 1 |
| [18,11,6,13,14] | [9,5,13,6,7] | 0 |

This source excludes the selected third prior case, not the complete A2 arm.

## Shared original histories

The exact public A2 unique-history API07a supplies actual23.take7=[16,11,8,10,9,12,9], H23(7)=1, actual24.take7=[14,3,18,1,0,6,0], actual25 sixth6 和 H25(6)=1.

Under the selected actual21 third-prior prefix, the exact131e public API supplies width>=8 和 actual22.take7=[18,11,15,4,5,16,Z], with Z=2 or11. Each branch is retained through its actual22 prefix; no H22(7) or H22(8) value is selected.

## Four scalar implications on the same original rows

At original22 depth8, the last output coordinate is
`(x+(Z+1)/10)%10+(Z+(x+H22(8))/10)%10=r23`.
The bounded inner quotient is0/1. Z2 makes the high summand2/3; Z11 makes it1/2. The low summand is<=9, so actual23 eighth r23<=12.

The exact original23 carry recurrence at index7 is
`H23(7)=(r23+H23(8))/10=1`.
Its original depth8 output is
`(r23+1)%10+(r23+H23(8))%10=u24`.
With r23<=12, H23(8)<=1 和 quotient1, this yields u24<=6. The valid r23=9/H23(8)=1 crossing is retained; it emits0. Phase23 has clock0, so no stationary-nine obstruction is used there.

The original24 seven-prefix has seventh coefficient0 和 low carry0 before eighth. Its original moving depth8 output at target25 index6 is
`u24%10+(0+(u24+H24(8))/10)%10=w25`.
Since u24<=6 和 H24(8)<=1, this yields actual25 seventh w25<=6.

The original25 depth7 projection bounds H25(7)<=1. Its separate carry recurrence at index6 gives
`H25(6)=(w25+H25(7))/10=1`.
That is impossible with w25<=6. All four carry observations come from the full original rows; the cropped edge arguments use those exact carries.

## Public compositions

The first public proof uses both exact source-only APIs to feed the private original22..25 contradiction. Its width8 is a conclusion of131e, never a new public premise. The actual25 six-prefix is reconstructed from the original five-prefix 和 the unique-history sixth coefficient.

The second proof crops the exact original23 seven-prefix to five 和 calls the public ec07 three-history endpoint. The first two alternatives are returned unchanged, including H21(5)=1/0. The third alternative contains the actual21 prefix excluded by the first endpoint.

## Source 和 dependency identity

Six complete structural helpers are byte-identical to131e. Four new scalar lemmas, one private physical adapter 和 two public compositions give13 declarations. Direct imports are three accepted physical foundations 和 three independently source-reviewed, native-pending public dependencies131e/07a/ec07. The generalized21 7f8 dependency is indirect through131e, with its final reviewed descriptor6d1d recorded.

Canonical source: lean/P196/W20ScalarT240/Terminal31ASecondThirdPriorCut.lean.
Canonical registry: lean/registry.d/W20Terminal31ASecondThirdPriorCut.json.
Canonical report: reports/W20Terminal31ASecondThirdPriorCut.md.
Supporting packet: research/checkpoints/494839-predecessor66/phase31-a-second-third-prior-cut/.

## Verification limits

Source author: root. Metadata assembly 和 independent source/math/API inspection: semantic_review. Source bytes remain exactly ec0f0fff7dd1b7db1bbc2fdfebf0801894f819e7. No compiler, checker, solver, census, endpoint audit, archive operation, ledger/cache write or ref change was performed. Source review does not establish native acceptance.
