# Shared 7/2 and 6/3 nine frontier

Status: SOURCE_ONLY_UNCOMPILED, author-reviewed only.

The generic module now has two public endpoints: the original full26 residual_third_zero_nine_frontier and the new full27 residual_third_six_seven_nine_frontier. The original26 public header and proof are unchanged. Its complete previous imported audit is the exact prefix of the current audit. The actual24 source and audit are byte-identical.

## One phase proof and one finite induction

Phase x w v s P Q i a records the same actual low/reflected carries and previous X coefficient a+9*backX(i−1). The shared high phase permits a=6 or7. A nine step changes its base to9−a, which is3 or2. The shared low phase forces another nine row. The explicit equality9−(9−a)=a restores the high phase.

Exactly one Nat.strongRecOn proof, finite_cycle, decreases P−i by two columns per continuing pair. The original finite_frontier now specializes that proof at a=7. Existing phase_seven and phase_two similarly specialize the common phase lemmas.

The boundary remains actual: W0=1 gives carryW1=0, and Q=P+1 gives backW(P)=0. A nine step has next backW=1, so it cannot reach P. The new27 endpoint requires only previous-column room i−1<P; its exact frame and positive i derive i<P internally.

## Complete local states and exits

| Base | Nine | Exit14 | Exit17-zero | Exit17-positive |
|---|---:|---:|---:|---:|
| 7 | 8 | 8 | 1 | 4 |
| 2 | 8 | 0 | 0 | 0 |
| 6 | 8 | 8 | 0 | 0 |
| 3 | 8 | 0 | 0 | 0 |

The new public CycleExitRows parameter keeps the W17 cases only with the explicit equality a=7. Its W14 row has
X_i=14−a+9*backX_i, V_i=S_i=9, M_i=0,
plus every actual low/reflected carry from the row.

At a=6, therefore, the finite exit must be W14/V9/S9/M0 with X_i=8+9*backX_i. The original a=7 exit alternatives remain.

The53 states are supplemental local DATA, not complete-word or actual196 models. The source proves the phase classifications using accepted column equations and linear arithmetic, not the saved table.

## Applying the new endpoint to Root's forward M6=8 row

Use the same x/w/v/s/m/P/Q, cursor i=8 and parameter a=6.
- The existing7<P premise supplies i−1<P.
- W0=1 is the first retained W-prefix coefficient.
- The current full34 forward result supplies X7=6+9*backX7, lowX8=backX7, low(W,V,S)8=(0,0,1), back(W,V,S)8=(1,1,1).
- Growth/nongrowth and the four pointwise edges are the same original hypotheses.

No new J/C7, future-Q, M-back6 or global-history premise is required. No actual M6=8 wrapper is silently added. The existing actual24 source remains unchanged, and Root may compose the new public27 endpoint with the already reviewed full34 result.

The source does not exclude Root's M6=17 branch and does not claim that every zero boundary is contradictory.

## Reproduction

The complete builder and input were saved/read back before generation. The complete author checker and input were saved/read back before execution. Two whole source constructions and two whole260-check/18-finding reports match. The independent forward399+20 report and the complete original zero-frontier packet are included in the input.

No Lean/native, host, provider-original, ref, admission or fixed15 scope action occurred.
