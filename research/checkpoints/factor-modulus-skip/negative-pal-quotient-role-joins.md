# Actual Pal8 and masked Pal1 negative-derivative component joins

This checkpoint extends [negative-derivative-width-role.md](negative-derivative-width-role.md). It is about actual finite safe paths in the original decimal reverse-and-add map, not a certified infinite orbit.

## Even-precision Pal8 join

The exact finite relay of NegativePal8Relay has a final original next equal to the next of a literal trailing-zero palindrome representative. With the definitions and width guards of the prior note, set J=j+k−5 and H=h−4. The realized palindrome is

    P8 = 84821 9^J 2367 0^H 7632 9^J 12848.

The representative 10 P8 and the age-four relay state have the same actual next, 11 P8, and are nonpalindromic. Its width and reversal are established by literal block normalization. This does not assert that the next Pal8 clock restores an inductive role.

- [NegativePal8Alias.lean](NegativePal8Alias.lean), exact blob `269a017bc31339dac4c997d1aaaca82ae2d5f10c`.

## Arbitrary palindromic 0/9 holes, masked Pal1 join

Fix k≥2, a=2k+1, T=10^k. For the true padded mask Z of length M−1, take the specified independent nonempty run list, with j≥2k+2, each run/gap length at least k+2, and outer symmetry (see actual_masked_pal1). Let V be any nonzero two-digit repdigit. The two actual negative-mask sources are

    nS = (2011·10^(a−4))·10^M − 1091 − VTZ
    nL = (1101·10^(a−3))·10^M − 1000 − 90TZ.

Their true widths are M+a and M+a+1. Both are safe and their exact common next is

    y = 1111·10^(a−3)·10^M − 10989 − 110TZ.

Additionally define J=M+a−6, W=10^J−1−10^(k−2)Z. The literal numeral P=100 [W padded to J places] 001 is a true palindrome. It obeys

    P = 101·10^(M+a−3) − 999 − 10^(k+1) Z,
    f(10P) = 11P = y.

Both 10P and y are nonpalindromic. All three representatives therefore inhabit one actual safe component. The realized palindrome P has width M+a. This is an unequal-width component edge allowing arbitrary lawful symmetric holes, not a finite sample. It yields no parameter-changing return to a source family.

- [NegativeMaskedPal1.lean](NegativeMaskedPal1.lean), exact blob `46c588163f166a4d4b86124c75457c3046cd5fe3`.

## Sign-switch and positive recurrence support

The literal positive/negative complement reembedding allows independent top and low caps and exact coefficient divisions. Its nondepleting added-run condition is obstructed after a separated coefficient step: that coefficient has residue 2 modulo 9, whereas the proposed nondepleting switch forces the rescaled coefficient to be 1. Thus this particular switch alone cannot replenish stock indefinitely.

The positive derivative oracle proves the exact original numeric step in the separated positive-positive form A·10^M + B + CZ with a true top cap and padded palindromic 0/9 mask, under its explicit finite separation bounds. Writing Φ_c(C)=10^c−R_c(C−1) and using b for the stored low-cap width, the coefficients become

    A' = A + 10^(a−b) R_b(B)
    B' = B + R_a(A)
    C' = C + 10^(a+1−c) Φ_c(C).

There is no implied claim that the finite separation guards persist for all later clocks.

- [DerivativeSignSwitch.lean](DerivativeSignSwitch.lean), exact blob `4627bb814521a05fcccfcfc09d8f74aaa603e7b7`.
- [PositiveDerivativeOracle.lean](PositiveDerivativeOracle.lean), exact blob `3aa9af2cedbd727da4d11b7d2c43118149d8dfe9`.

All four exact source blobs above passed independent strict Lean 4.19 and official kernel replay using only standard axioms. No unbounded safe component, full Lychrel proof, or eternal separation follows yet.
