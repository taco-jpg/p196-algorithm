# Original A3 R5 eighth refinement

Status: complete source; independent review pending; native elaboration, official replay 和 endpoint audit pending.

Source: 5a8eb1a93eeb43c262eca8586dcabfc6bea2dd8c, 29,004 bytes, SHA256 6e95ad6b5b0c6cd11a60f1ef2cc5fc4dec0ae93e2fbe28c7e36aeabf4814091c.

## Scope

Write Q_s = rows.getD(b+s,[]), a_s(i) = Q_s.getD(i,0), 和 H_s(k) = highCarry(b+s,Q_s,k). Coefficient indices are zero based; H_s(k) is the genuine omitted-suffix high carry at depth k.

The public endpoint assumes only original capsB, b=0/80/160, Q31.take5=[8,10,10,9,13], Q27.take5=[14,13,6,4,6], Q25.take5=[8,12,10,5,11], 和 a23(6)=5. It proves width>=10, H26(6)=0, 和 seven correlated actual21--27 histories. There is no additional width, inward-bit, centre, parity or selected-eighth premise. There is no whole-R5 exclusion.

The direct public dependencies are the reviewed original A3 Remaining, BackwardHistory 和 Eighth endpoints. The four other imports are existing accepted PrefixWindowCaps, ExceptionalHead, JointPhysical 和 Tail. Six complete structural helpers are copied byte-exactly from the current reviewed Eighth source043135; twelve small scalar lemmas 和 one complete actual-row adapter are new.

## Previously established actual profiles

The Remaining two-profile endpoint, selected by a23(6)=5, gives:

- Q23.take6=[16,11,8,10,11,13], H23(7)=1.
- Q24.take6=[14,3,18,1,4,7], a24(6)=12, H24(6)=1.
- a25(5)=10, H25(6)=1, a26(5)=2.

The earlier-history endpoint gives a21(6)=9, H21(7)=1, a22(6)=9, H22(7)=0, a20(7) in {7,16}, 6<=a21(7)<=17, 和 width>=9. BackwardHistory supplies Q21.take6=[9,5,13,6,8,7], Q22.take6=[18,11,6,13,16,15], Q20.take4=[12,15,9,3], a20(4) in {3,12}, a20(5) in {5,14}, a20(6) in {2,11}. Eighth supplies a23(7) in {13,14,17,18}.

Each prefix is extended on its own original row with take_succ_getD. No crop at one depth is substituted for an independent carry at another depth.

## First eighth correlation

Let P=a21(7), e=H21(8), S=a22(7), d=H22(8), U=a23(7). The actual21 和22 depth8 equations are

P%10 + (P+e)%10 = S,
(S+1)%10 + (9+(S+d)/10)%10 = U.

The genuine recurrences give (P+e)/10=1 和 (S+d)/10=0. Their source-bound facts give e,d<=1. Together with the existing U domain these yield exactly:

| P | e | S | U |
|---:|---:|---:|---:|
| 11 | 1 | 3 | 13 |
| 12 | 0 | 4 | 14 |
| 13 | 1 | 7 | 17 |
| 14 | 0 | 8 | 18 |

The coefficient9 crossing is kept: P=9/e=1 would give S=9, but then U=9, outside the established U domain. It is excluded by that actual output, not by an assumed fixed inlet.

Let h=H23(8), W=a24(7), Y=a25(6), f=H25(7). Actual23 depth8 和 moving24 depth8->7 give

U%10 + (U+h)%10 = W,
(W+1)%10 + (12+(W+H24(8))/10)%10 = Y.

The actual25 recurrence is (Y+f)/10=1. Keeping all bit possibilities first yields six correlations:

| U | h | W | Y |
|---:|---:|---:|---:|
| 13 | 0 | 6 | 9 |
| 13 | 1 | 7 | 10 |
| 14 | 0 | 8 | 11 |
| 17 | 1 | 15 | 9 |
| 18 | 0 | 16 | 10 |
| 18 | 1 | 17 | 11 |

In particular, W=9 is considered with both possible actual H24(8) values before its output conflicts with (Y+f)/10=1.

## Genuine width10 和 the next lower bound

Put N=a20(8). The original moving20 depth9->8 equation, with a20(7)=7/16 和 the actual earlier low carry, gives

N+7=P or N=P+2.

The preceding low carry is proved <=1 from the actual bounded source coefficients; it is not introduced as an independent bit.

If width=9, the real scalar tail gives N in {14,2,8}. The relation above forces N=14 和 P=12. The paired eighth profile then forces e=0. For b=0/80/160, scalar(b+20)=14 implies scalar(b+21)>=10. Thus actual21 ninth is at least10, contradicting H21(8)=(a21(8)+H21(9))/10=0. Therefore width>=10.

The original20 depth10->21 depth9 projection is now available. Its high summand is N or N+1 reduced modulo10. Since N+7=P or N=P+2, it gives

P <= a21(8)+8.

No value of the next low digit or H20(10) is fixed. The bound is obtained from the complete actual20 edge projection.

## Excluding U18 with zero high carry

Assume U=18 和 h=0. The paired prior forces P=14,e=0,S=8. Let n=a21(8), a=H21(9), v=a22(8), d=H22(9), x=a23(8), c=H23(9).

The new lower bound gives n>=6. The actual21 recurrence gives (n+a)/10=0. Actual21 和22 depth9 give

(n+1)%10 + (n+a)%10 = v,
v%10 + (8+(v+d)/10)%10 = x.

For n=6,7,8 the next coefficient v is13..18, giving x>=12. The genuine n=9/a=0 wrap yields v=9 和 x=17/18. Every possibility contradicts the genuine actual23 recurrence (x+c)/10=h=0. Hence U18 requires h=1.

## U14 forces H25(7)=1

Assume U=14. The prior is P=12,e=0,S=4; the future is h=0,W=8,Y=11. The moving20 lower bound gives n=a21(8)>=4. The same actual21/22 depth9 equations, now with S=4, imply x=a23(8)>=5. The exact x=5 endpoint is retained.

Because h=0, (x+H23(9))/10=0. Actual23 depth9 therefore gives a24(8)=9 or a24(8)>=11. The9 case comes from the valid x=9/H23(9)=0 crossing.

Moving24 depth9->25 depth8, with W=8, gives a25(7)>=10 for both source alternatives. The genuine recurrence H25(7)=(a25(7)+H25(8))/10, together with the actual depth7 bit bound, forces f=1. H25(8) itself is not chosen.

## Final actual25--27 correlation

The original25 depth6 edge, with its actual H25(6)=1, fixes Q26.take6=[17,5,1,12,3,2]. Let Z=a26(6), T=a27(6). Actual25 和26 depth7 give

(Y+1)%10 + (Y+f)%10 = Z,
Z%10 + (2+(Z+H26(7))/10)%10 = T.

Since Y is9/10/11 和 (Y+f)/10=1, the five possibilities are

(Y,f,Z,T)=(9,1,0,2),(10,0,1,3),(10,1,2,4),(11,0,3,5),(11,1,4,6).

Thus Z<=4; the actual H26(7)<=1 gives H26(6)=(Z+H26(7))/10=0. H26(7) remains unspecified.

Joining these actual correlations with the two new restrictions gives the public seven tuples:

| P | e | S | U | h | W | Y | f | Z | T |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 11 | 1 | 3 | 13 | 0 | 6 | 9 | 1 | 0 | 2 |
| 11 | 1 | 3 | 13 | 1 | 7 | 10 | 0 | 1 | 3 |
| 11 | 1 | 3 | 13 | 1 | 7 | 10 | 1 | 2 | 4 |
| 12 | 0 | 4 | 14 | 0 | 8 | 11 | 1 | 4 | 6 |
| 13 | 1 | 7 | 17 | 1 | 15 | 9 | 1 | 0 | 2 |
| 14 | 0 | 8 | 18 | 1 | 17 | 11 | 0 | 3 | 5 |
| 14 | 0 | 8 | 18 | 1 | 17 | 11 | 1 | 4 | 6 |

## Verification boundary

All nineteen complete declaration blocks are present in the Lean source. The six copied helpers have exact body identities. The twelve new scalar lemmas split bounded quotient or bit alternatives while retaining their original equations; the complete adapter binds those equations to genuine row prefixes and adjacent high-carry recurrences.

This packet claims source completion and exact remote byte readback only. Independent review, native elaboration, original official replay, endpoint audits 和 canonical acceptance remain pending. No compiler, solver, census, fixture, archive, cache, ledger or ref action was performed. The original working argument e87a67f remains preserved.
