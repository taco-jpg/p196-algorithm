# CP248: actual return-five restriction

P196 remains unresolved. All statements below retain the SAME capsB width rows=true, base in {0,80,160}, actual row family, and the stated width. A return row is exactly rows[((base+80)%240)]; words at different bases are not identified.

## Six accepted modules, 32 clean audits

| Module suffix | Source blob | Native seconds | Clean audits |
|---|---|---:|---:|
| Terminal9FiveThirteenAlgebra | 70f0cc1d959512b46d561ceeec768ff4fb80162d | 1.947977 | 6 |
| Terminal9FiveThirteenActual | 9e1db818ee424439c1840a3f8dbe45fb6e09925d | 1.103848 | 1 |
| Terminal5TenFourExcludedAlgebra | 3f398b19363d8510bf2292c11bbb13ebdc92c400 | 1.755273 | 10 |
| Terminal5TenFourExcludedActual | ebd32992b314f0d2cfc0991271218dd307f7815b | 5.388130 | 3 |
| Terminal0SixTenFiveAlgebra | 00bcedd74e0d60a5fc06a63dc127a21ec3a9e3ee | 8.014738 | 9 |
| Terminal0SixTenFiveActual | d6fe7d2d7a095b5d4b522ffcf3f06161e24f8b8e | 4.446974 | 3 |

The raw driver counter for TenFour Algebra is8 because it excludes two empty-axiom lines. Both empty audits are present in the saved stdout, making10 clean audits. No original receipt was changed. All exported audited proofs use only standard Lean foundations; no sorry, admit, or extra axiom occurs.

## New actual results

`Terminal9FiveThirteen.caps_phase9_513_excluded`: at width>=2, actual phase9.take2=[5,13] implies False. Exact actual transitions through phases10--13 conflict with the required heads at12 and13.

`Terminal5TenFourExcluded.caps_phase5_7104_excluded`: at width>=3, actual phase5.take3=[7,10,4] implies False. Each actual carry branch reaches an earlier head contradiction or the excluded phase9 [5,13]. Supporting actual theorems exclude phase8 [1,14,p] with p<=18 and phase9 [5,v] with v<=8.

`Terminal0SixTenFive.caps_base_1736105_phase3_cut4_zero`: at width>=5, actual base.take5=[17,3,6,10,5] and actual phase1 Hcut4=1 imply actual phase3 Hcut4=0. The alternate carry produces the excluded phase5 [7,10,4].

`caps_base_173610517_excluded`: at width>=6, actual base.take6=[17,3,6,10,5,17] implies False. The accepted high-sixth inlet theorem forces the phase1 carry. Three actual edges then give phase3 fifth=10+b, whose actual cut4 is1, contradicting the previous theorem.

`caps_phase76_12043_next_five_tighter`: at width>=7, actual phase76.take7=[1,2,0,4,3,w,z] and next fifth=5 imply next sixth in {9,15,16,18} and next-base phase3 Hcut4=0. This strengthens CP247's {9,15,16,17,18} cover and reuses its accepted width7 SeventhProfile. It does not close the entire fifth3 branch.

## Preserved failure and current work

Original37259c failed its first native invocation after1.898647s on a List-tail proof obligation. Corrected70f0cc preserves the mathematical statement; the original source and full receipt are retained separately. CP247's rejected seven-exclusion is not used: the correct accepted result is that actual phase5 [7,10,7] forces Hcut3=1.

The new shared phase5 [7,10,3,0] exclusion is a prospective Root obligation, not an established result. Frontier owns the fourth1 counterpart and the shared phase11 two-cell profile. These may combine with its x3/y13 attachment and Semantic's x7 work. Current source-only supplier packets are included with their exact status.
