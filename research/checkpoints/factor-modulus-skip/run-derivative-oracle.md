# Exact run derivative reversal

This is a reusable original-decimal reversal proof for the pal-mask derivative arithmetic. The proof uses actual normalized block words, not a fictitious unconstrained mask, and works whether the declared amplitude precision c exceeds a+1 or not.

A nonempty list of runs (h_i,g_i) gives each 1-run length h_i and the following zero-gap length g_i. Let T=sum_i(h_i+g_i), M=j+T. The integer mask K is the literal binary-run mask with every 1 replaced by 9 and a low zero gap j. Thus K=9Z for the ordinary binary mask Z. Each h_i,g_i is at least c; require 0<C<10^c, C units nonzero. The low cap B is positive and <10^b, with b≤j and b≤a; A is a true a-digit positive top.

The signed source integer is N=A*10^M-B+C*K. Its actual normalized low-to-high blocks are:
- (j, 10^j-B),
- first negative run (h_0,10^h_0-C-1),
- following positive gap (g_0,C-1),
- subsequent negative/positive pairs (h_i,10^h_i-C),(g_i,C-1),
- true top (a,A).

The first negative pulse has incoming subtraction borrow 1, while all later negative pulses start with borrow 0; the final positive pulse clears borrow before A. A bounded and canonical full numeral is proved.

Let Phi_c(C)=10^c-R_c(C-1), with R_c padded reversal. The exact original reversal balance is
```
10^c [ R10(N)+11·10^(a+T-1) ]
  = 10^c [ R_a(A)+10^(M+a-b) Phi_b(B) ]
    +10^a Phi_c(C) R_M(K).
```
This includes the first-borrow correction and true top. The multiplicative balance avoids fractional exponent arithmetic when c>a+1; specializing the known palindrome or reflection of K gives the desired derivative formula. No claims about actual orbit recurrence, palindrome safety of arbitrary masks, or admissibility of an arbitrary non-run word are made.

## Verification
Exact [RunDerivativeOracle.lean](RunDerivativeOracle.lean) blob a3ecd59d446a095493c03dbd44c2c1d21ee65f5d. Independently strict Lean 4.19 + official lean4checker PASS, four endpoints whole_num, pair_rev, first_reverse and derivative_balance have only propext and Quot.sound. No sorry, admit or native_decide.
