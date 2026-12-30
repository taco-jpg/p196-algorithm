# History C: four necessary actual25/26 fifth profiles

Status: complete Lean source; independent review, native compilation, canonical replay and endpoint audit pending.

## Original-row theorem

Premises are original caps, b=0/80/160, actual31.take5=[8,10,10,9,13], and actual27.take5=[14,13,6,8,16]. No extra width or inward-carry premise is added. Q(s) is the original row rows.getD(b+s)[]; every H_s(k) is its actual highCarry(b+s,Q(s),k).

Every resulting case has H25(4)=0 and H26(3)=0:

| Actual25.take5 | H25(3) | H25(5) | Actual26.take5 | H26(4) | H26(5) |
|---|---:|---:|---|---:|---|
| [8,12,10,3,4] | 0 | 1 | [17,5,1,7,9] | 0 | 0 |
| [8,12,10,3,9] | 0 | 0 | [17,5,1,7,18] | 1 | unspecified |
| [8,12,14,13,8] | 1 | 1 | [17,5,10,7,18] | 1 | unspecified |
| [8,12,14,13,9] | 1 | 0 | [17,5,10,7,9] | 0 | 0 |

These are necessary profiles, not claims that a case is realizable or that history C is fully excluded.

## Same actual26 fourth/fifth inverses

The reviewed e935 history theorem gives actual28.take3=[9,7,13] in each branch. Exact52d4 then pairs actual25 third10/H25(3)=0 with actual26 third1, or actual25 third14/H25(3)=1 with actual26 third10. Exactc04b fixes the corresponding second coordinates12/5.

Write x,u,v for actual26 third/fourth/fifth. Its depth4 output to actual27 fourth8 restricts u to7 or16. Its depth5 output16 then gives either u7/v9/H26(5)=0 or v18. Both equations use the same actual26 row. Actual H26(4) is linked to v and H26(5) by the genuine suffix recurrence.

## Actual25 third10

Write w,y for actual25 fourth/fifth. The actual H25(3)=0 and fourth output u yield either u7/w3/H25(4)=0, or u16/w7/H25(4)=1.

The latter requires v18. But the same actual25 fifth equation with H25(4)=1 produces at most17. Its y9/H25(5)=1 crossing emits9 and is explicitly retained in the upper bound. Therefore w7 is impossible.

For w3/H25(4)=0, the fifth equation gives y4/H25(5)=1/v9 or y9/H25(5)=0/v18. The second valid coefficient9 case remains in the theorem.

## Actual25 third14

Exact2a285 bounds fourth25 by15. With actual H25(3)=1, the fourth output u7/16 therefore fixes w13/H25(4)=0/u7; the otherwise possible w17 exceeds that original-row bound.

Root's exact638809 public theorem caps_phase25_fourteen_thirteen_fifth_ge_eight applies to SAME actual25.take4=[8,12,14,13] and gives y>=8. It uses reviewed719e actual24.take5=[14,3,18,5,8] and the actual moving24 depth6 edge. This source imports that public endpoint and does not duplicate its physical proof.

The actual fifth equation (y+1)%10+(y+H25(5))%10=v, with H25(4)=0 and v9/18, now leaves y9/H25(5)=0/v9 or y8/H25(5)=1/v18. The y9 crossing emits9 and is retained. No stationary-tail contradiction is inferred at source25.

## Carries, crops and provenance

Six complete private helper declarations are copied exactly from e935, with byte/hash identities in HELPER_IDENTITY.json. Seven new scalar lemmas handle the bounded coordinate inverses. The public adapter uses actual25 and actual26 partial edges at depths4 and5, linked by highCarry recurrences at3 and4. Original WidthSix supplies every crop.

Fourth26=7 and the actual next carry<=1 give H26(3)=0. When fifth26=9, the same26 profile yields H26(5)=0 and the recurrence gives H26(4)=0. When fifth26=18, only H26(4)=1 is fixed; H26(5) is not chosen.

No compiler, replay, endpoint audit, solver, census, native constructor execution, cache/ledger mutation or ref action was performed. Imported research sources remain subject to canonical verification.
