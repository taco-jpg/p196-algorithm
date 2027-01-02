# Effective-cap no-pad boundary amplitude repick (strict Lean)

Let H=10^span and S be a nonzero palindromic binary mask of length span with occupied endpoints, all runs/gaps long enough for the declared effective cap precision p. Put Z=9S and
```
W(C,D,T)=CZ+(T-C+1)H+C-D.
```
Require 0<C,D<=10^p, 10^(p-1)<=T<10^p, and the disjoint physical run/gap bounds. In the normalized complete word the first and last cap blocks have exactly width p. A run of h occupied mask digits has padded low block 10^p-C, nine stock of length h-p, and padded high block C-1; the leftover gap has length g-p. The first low block is instead 10^p-D, and last high block T. This is true width span+p.

Writing Phi_p(C)=10^p-R_p(C-1), exact reversal gives the additive balance
```
R(W)+R_p(C-1)+H R_p(D-1) =
  Phi_p(C) Z+R_p(T)+H R_p(C-1).
```
Thus for fixed T,D, any two coefficients satisfying C+Phi_p(C)=C'+Phi_p(C') give exactly the same original reverse-add next value. Both true widths are equal. A nonpalindrome guard is simply the mismatch between the first low cap and the reversal of the last high cap. These statements are proved by the published Lean module, including a numeric adapter from the extra-pad boundary geometry.

For the preceding boundary-GG relay with a>=2,Q=10^a, C=Q-1, A=8U_a, B=A+4 and span=M-1, its effective cap precision is p=a+1, D=C+B and T=10A+C-1. Choose C_alt=Q+10. The two scalar responses C+Phi_p(C)=C_alt+Phi_p(C_alt)=2Q+9 coincide. With the original T,D kept exactly fixed, the actual safe no-pad alternate is
```
N_alt=N+11(9S-10^(M-1)+1).
```
It has the same original next and same true width as N, with an inner coefficient divisible by 10. If the mask is all ones this is only a reparametrization of the same numeral; if an interior gap is present the new numeral is distinct. No multiplication or nominal rank relabeling is used as a component edge.

Independently strict Lean 4.19.0 with warnings as errors and official lean4checker PASS on exact blob 2e1986b0b86c9c7fefe3d69c250618193bf9d29e. Endpoints `same_response`, `noPad_full`, and `FixedCaps.boundary_amplitude_zero` use only standard axioms. The companion check independently executes original BigInt reversal and all digit sums on varied literal one-to-five-run masks. This is a same-width amplitude repick, not mask-stock renewal or an actual unbounded component.
