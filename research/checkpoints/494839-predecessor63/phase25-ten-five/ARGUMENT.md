# Original25 ten-five earlier history

Status: complete source; independent source/math/API review pending; uncompiled, unreplayed.

## Scope 和 notation

Let Qs be the SAME original row rows.getD (b+s) [], with b=0,80,160. Hs(k) is highCarry (b+s) Qs k. All coefficients are natural numbers. The source imports only seven already accepted foundations, including the actual Light6 Terminal24SecondThree 和 Terminal20To22Profile sources. No phase31 premise or new width/carry premise is introduced.

The two endpoints belong to Terminal25TenFiveEarlier:

1. Q25.take4=[8,12,10,5] implies Q24.take5=[14,3,18,1,4], Q23.take5=[16,11,8,10,11], H23(5)=1.
2. Q25.take5=[8,12,10,5,11] additionally implies Q24.take6=[14,3,18,1,4,7], Q23.take6=[16,11,8,10,11,13], H23(6)=0, H24(5)=0.

The second result leaves H24(6) unspecified. H24(5)=0 is obtained only after fixing the sixth coefficient7; it is not asserted by the first endpoint.

## Original24 five-prefix

The accepted original23/24 profile gives Q23 second11 with H23(2)=0, Q24 second3, 和 Q24 third9 or18. The accepted original20–22 profile supplies the SAME Q22 second11.

Write Q24.take5=[14,3,z,w,v] with the actual depth5 inlet c. The moving24 equations into [8,12,10,5] imply:

- w=1 or10;
- v=4 or13;
- z=9 forces w=1.

All nested quotient bits are the actual terms in those equations. The bounded bits are split explicitly before arithmetic normalization.

The z=9 arm uses the copied original23 third inverse. It forces Q23 third4 or9 with H23(3)=0. Since w=1, the original23 fourth equation forces Q23 fourth0. The SAME original22 edge, whose first two coefficients are [18,11], has a strictly positive fourth output under those third4/9 alternatives. This contradiction removes z=9. The coefficient9 crossings are retained before their contradictions.

Thus z=18, Q23 third8, H23(3)=1. The actual fourth edge then has two alternatives:

| Q24 fourth | Q23 fourth | H23(4) |
|---|---|---|
| 1 | 10 | 1 |
| 10 | 15 | 0 |

In the first arm, target24 fifth4/13 yields (Q23 fifth,H23(5),Q24 fifth)=(11,1,4) or(16,0,13). The copied original22 bound for target23 prefix[16,11,8,10] gives fifth23≤14, removing16.

In the second arm, the same target24 fifth4/13 requires Q23 fifth1 or6. The copied original22 lower bound for target23 prefix[16,11,8,15] gives fifth23≥8, so that arm is impossible.

This proves the first endpoint without selecting any unproved inward bit.

## Original23/24 sixth pair

Assume additionally Q25 fifth11. Accepted caps_width_six supplies the necessary width; the new statement does not require a stronger width assumption.

The SAME moving24 depth6→target25 depth5 equation now is

  x%10 + (4+(x+H24(6))/10)%10 = 11,

so x=Q24 sixth is7 or16. H23(5)=1, the actual stationary23 depth6 edge 和 the high-carry recurrence yield exactly:

| Q23 sixth | H23(6) | Q24 sixth |
|---|---|---|
| 13 | 0 | 7 |
| 17 | 1 | 16 |

The source coefficient9/high1 crossing produces an incompatible target value and is handled explicitly.

## Excluding the second pair on original22

The full actual23.take6=[16,11,8,10,11,17] is projected to depth5. The SAME original22 depth5 edge gives

  Q22.take5=[18,11,q,r,s],
  q∈{6,15}, r∈{4,13}, s∈{7,16}.

All four q/r products remain. The original22 depth6 output17 then forces s=7, Q22 sixth9, H22(6)=1.

At original22 the clock is1, advance is0, 和 leftLow is1 at its actual cut. For each retained q/r product, normalizing [18,11,q,r,7,9] from that actual low inlet yields L22(6)=0. Applying the accepted StationaryNineTail dual theorem to the full original22→23 edge at d=6 contradicts the actual target H23(6)=1.

This application is at original22, not odd original23. Its source 和 target suffix carries come from the SAME original rows; no independent carry is substituted.

Hence only Q23 sixth13/H23(6)=0 and Q24 sixth7 remain. The actual Q24 recurrence H24(5)=(7+H24(6))/10, together with H24(6)≤1, gives H24(5)=0.

## Source provenance 和 limits

Fourteen complete declarations are copied exactly from ff4a2552a4b927bb65ee9755e6fc3ca5b483a1a5. The complete caps_edge helper is copied from 11e038baa7c79cee7d0d21ec871a403c999bb527. HELPER_IDENTITY.json binds all fifteen exact bodies separately from the seven new scalar lemmas, one new private actual adapter 和 two public actual adapters.

The existing accepted Light6 sources are cc2d5cac74162ab026032000ed4dcffebcf4cd8c 和 7784d42b11e7cf1a89b3a24655dcfbd6bd8538a7. Their published original run is51741908784; no repeated archive or proof work is performed here.

The A-forward sixth theorem is not imported. No A3 contradiction, whole-A exclusion, P196 result, compiler success, replay acceptance or endpoint-axiom audit is claimed. Source construction, exact text/hash checks 和 independent source review are separate from native verification.
