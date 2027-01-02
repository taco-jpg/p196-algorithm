# Dense alternating species: guarded three-clock / one-clock role exchange

**Finite relation only.** This is not a repeatable scaling or a Lychrel existence certificate. It does not extend the trajectory beyond the displayed common future.

Let each decimal block parameter h be even ≥4. Define M_h=10^h−1 and R_h=M_h/99. In the binary mask E, a symmetric species S_h is R_h of width h−1 (alternating 1/0 with endpoints1), while an oriented species A_h is 10R_h of width h (alternating, high end1, low end0). Each chunk has an equal-kind equal-h mirrored partner; allow a blank or single central chunk. Each separating gap has ≥6 zeros; the outermost pair consists of A chunks. Let m be the total mask width, n=d99E.

At a chunk of old anchor i, use M_h multiplied by the displayed scalar. The high/low partner anchor sums are m−h for A and m−h+1 for S. Define Φ_p(c)=10^p−rev_p(c−1), using padded reversal. For c≤10^p and p≤h, original normalization gives rev_{h+p}(cM_h)=Φ_p(c)M_h, even with leading padding. This identity follows from cM_h=(10^h−c)+10^h(c−1) and the complement formula for the low block.

For 2≤d≤9, the first clock is F: A coefficient becomes 9d+11, S coefficient becomes 11. The S numerator now overflows its assigned width by one digit, so the next reflection of that block is shifted one column toward the low end (not an extrapolated disjoint reversal). The exact second clock gives A coefficient v=18d+11 at i, S coefficient209 at i−1. If d≤4 the second clock is F; if d≥5 it is G. For the six permitted d, local scalar responses at the third clock are:

| d | old-A response | old-S response at i−1 | new scalar d' | precision p' |
|---:|---:|---:|---:|---:|
| 2 | 83 | 407 | 36 | 2 |
| 3 | 119 | 407 | 32 | 2 |
| 5 | 1100 | 2189 | 121 | 3 |
| 7 | 506 | 2189 | 187 | 3 |
| 8 | 704 | 2189 | 165 | 3 |
| 9 | 902 | 2189 | 143 | 3 |

The response old-A = d'+Φ_{p'}(d'), old-S = 10d'+Φ_{p'}(d'). Replace each old A with S at the same position, each old S by A at i−1. This defines E' of width m−1 with true root S; numerically E' replaces every old 10R_h block by R_h, leaving old R_h blocks unchanged. Thus 99d'E' uses the above scalar responses and
```
f^3(99d E)=f(99d' E').
```
All guards are physical. Widths of n, f(n), f²(n), n' are respectively m+2,m+2,m+p',m+p'. The common future has width m+q with q=2 for d=2, q=4 for d=5, q=3 otherwise.

Nonpalindromicity follows from the outer cap. Each relevant outer block is cM_h (common future included), with c as follows:
| d | n | f(n) | f²(n) | common | n' |
|---:|---:|---:|---:|---:|---:|
| 2 | 20 | 29 | 47 | 83 | 36 |
| 3 | 30 | 38 | 65 | 119 | 32 |
| 5 | 50 | 56 | 101 | 1100 | 121 |
| 7 | 70 | 74 | 137 | 506 | 187 |
| 8 | 80 | 83 | 155 | 704 | 165 |
| 9 | 90 | 92 | 173 | 902 | 143 |
The actual leading p-digit cap is c−1, and the trailing p-digit cap is 10^p−c, where p=digits(c−1). Their padded reversals differ in every case. The guard h≥4 ensures p≤h and all these caps lie within their exterior blocks; gap≥6 ensures no overlap from another block.

Independent literal checker `dense-species-role-swap.js`, blob `cc90ca04abb7501e9a08039cb2768e9f33ec314e`: PASS80 mirrored skeletons, 480 exact unequal-age exchanges, 2400 safe rows. Original numeric Lean proof uses a recursive shape and padded reversal at every state. Its local reverse-factor lemma is valid with extra leading padding; for the overflowing S block it uses the identity R_{W+1}=10 R_W rather than silently discarding padding.

The reverse exchange cannot simply return to the six one-digit d values at any separated age: it would require old-A response 10Φ(d)=110, while that coefficient starts ≥320 and strictly grows when separated. The finite role exchange does not imply that the growing scalar can be accommodated forever inside fixed gaps.

Exact `DenseSpeciesRoleSwap.lean` verified blob `7675528d3f8fa446490f9b9144565e2917390d03`, independently strict Lean4.19 and official lean4checker PASS eleven endpoints, only propext/Classical.choice/Quot.sound, including actual safe common future and exact true widths. Component exchange remains finite.
