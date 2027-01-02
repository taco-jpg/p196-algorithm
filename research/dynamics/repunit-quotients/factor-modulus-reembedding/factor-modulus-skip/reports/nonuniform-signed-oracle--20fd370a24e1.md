# Nonuniform signed-decimal reversal oracle

This is an independently kernel-checked extension of [SignedBlockOracle.lean](SignedBlockOracle.lean). The old theorem assumes one common gap and true same-width palindromic amplitudes with nonzero units. The new theorem permits arbitrary gaps, arbitrary signed padded amplitudes, arbitrary trailing zeros, arbitrary nonpalindromic digits and arbitrary sign patterns.

Set a=k+1, H=10^a, R(c)=paddedReverse a c, K(c)=H+R(c)-R(c-1). Each signed amplitude is represented by exclusive nonnegative parts x_i,y_i < H. The actual exponents satisfy e_0=0 and e_(i+1)-e_i=a+z_i for arbitrary z_i>=0. At the highest index d require 10^(a-1)<=x_d-1: then the top is positive and retains true width a even after incoming borrow. This guard is explicit; no leading-zero convention is changed.

The original numeral is N=sum_i (x_i-y_i)10^e_i. Starting incoming borrow b_-1=0, the actual outgoing subtraction bit b_i is 1 iff x_i<y_i+b_(i-1). The top outgoing bit is zero. The exact literal reversal is
```
R10(N) = sum_i [ R(x_i)-R(y_i)
                 + K(x_i+y_i)*(b_i-b_(i-1)) ] * 10^(e_d-e_i).
```
In Lean, all signed differences become equivalent balanced natural-number equalities. The local normalized block equality, with P=10^(a+z), Z=10^z, incoming u and outgoing e, is
```
R_p(block) + Z R(y) + Z K(x+y) u + e
    = Z R(x) + P u + Z K(x+y) e.
```
Multiplying each block by the exact reversed suffix scale telescopes every borrow boundary, including the true top. The result is the original numeric reversal, not a padded approximation. The proof includes the exact canonical width and a necessary-and-sufficient palindrome balance; it does not guarantee safety or an inductive recurrence for any arbitrary input.

## Verification
Exact source [NonuniformSignedOracle.lean](NonuniformSignedOracle.lean), Git blob 947b50cd386935da7349015b36ff05cc2b82b597, independently strict Lean 4.19 and official lean4checker PASS. All five endpoints local_rev, true_width, numeric_oracle, step_oracle, palindrome_iff_balance have only propext and Quot.sound. No sorry, admit, or native_decide. This is an arithmetic adapter, not a Lychrel seed. The result is independent of sign reciprocity and can be used to audit variable precision and contact transfers.
