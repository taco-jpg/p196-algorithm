# Exact all-width central-pal ancestor

This extends the verified finite central-pal alias/cascade in [CentralPalCascade.lean](CentralPalCascade.lean) with a new two-clock ancestor. It does **not** establish an unbounded safe component or a Lychrel seed.

For integers `v,m ≥ 6`, put
[
 U=10^{2v+m+2},\qquad W=10^v(10^m-1).
]
The original operation is `Lychrel196.step`, without a changed reversal convention. Let
[
N=100U-1099\,10^v+11,\quad F=111U+1099W+10,\quad Y_1=121(U+1)+12089W.
]
The literal high-to-low blocks of (N) are
`9^(v+m) | 8901 | 0^(v-2) | 11`.
Its reversal is (11U+1099\,10^{v+m}-1). The first actual sum (F) has the padded blocks `111 | 0^(v-3) | 01098 | (10^m-1099) [m slots] | 10 [v slots]`. Its actual reversal is (10U+10990W+111).
Consequently (\operatorname{step}(N)=F) and (\operatorname{step}(F)=Y_1).
All three actual integers are nonpalindromic. The widths are exactly (2v+m+4) and (2v+m+5) for (N,F).

For (m=2k+4), (k\ge1), the first two widths are even and odd respectively. The quotient/remainder lemma `center_digit` identifies the actual middle digit of (F) as 9: (F=(10j+9)10^{v+k+4}+r), (0\le r<10^{v+k+4}). Thus its raw center is 18, not a virtual center. The original arithmetic proof of nonpalindromicity holds regardless of parity. In the even-source specialization, the folded words (ordinary pairs + true center) are `[10,10] 9^(v-2) [10,9,18,17] 18^k` and `[1,2,1] 0^(v-3) [1,1,9,17,17] 18^(k-1), c18`, respectively. The exact literal arithmetic and center are the kernel-checked statements; these folded display rows are explanatory.

## Verification
Lean 4.19 strict warnings-as-errors plus official lean4checker independent replay PASS, exact Git blob `49ff84c38ea59329889483f72719de610ae96431`. Endpoints `steps`, `true_widths`, `center_digit`, `safe_ancestry` use only `propext, Quot.sound`. The source uses `CentralPalCascade`, which in turn imports the verified original numeral/reversal adapters. No sorry, admit, or native_decide. The theorem proves safe finite ancestry for all parameters, not an infinite trajectory. No parameter-shifting return has been established.
