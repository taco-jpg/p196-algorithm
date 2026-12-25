# Sharper escape from the fixed ten-column signature

## Status and immutable baseline

This is a separate append-only source variant of the uncompiled module at pair 729f2714bb736e861bcef5ace615f6fee353e7af. Both earlier public declarations, all four earlier private declarations, their proof bodies, and the complete 2134-byte imported audit prefix remain byte-identical. The original ten-column local certificate at 9bd9e7034d6355fec9e95d3cd1da5981c88826df is also unchanged.

The new pair is 18687946c149ab34b0dd0db89d0cc66d7f0d52af. It has not been compiled, replayed, imported-audited, or independently reviewed. The source imports only the existing Foundation.

## New actual-row conclusion

The endpoint selected_ten_column_signature_forces_third_upper_one uses the SAME iterPairs rows R k and widths W k. It retains the actual clock 010100100, the neighboring coefficients R 1 9 = 12, R 3 9 = 5, R 6 9 = 0, and the exact low10 array [1,1,0,0,1,1,0,1,0].

Write h_k = carry (R k) (W k - 10). The new endpoint assumes only:
h_2 = 0, h_4 = 0, h_5 = 1, h_8 = 1,
and proves h_3 = 1.

Neither h_1 nor h_6 is fixed. Both remain the actual bounded cuts of their own rows. The explicit generic physical range premise is 11 <= L. The already source-reviewed canonical central-high theorem supplies 19 <= W 0 under its original eight actual196 callers; no stronger actual196 caller is introduced here, and no canonical composition is authored.

## Why the two formerly fixed cuts cannot rescue the signature

Suppose h_3 = 0. At column 10, the row1 growing emission has right contribution (12 + h_1) % 10 = 2 + h_1. The same actual carry bound gives h_1 <= 1. Therefore x_2 >= 2 regardless of h_1.

Exactly as in the prior scalar argument, h_2 = h_3 = h_4 = 0 implies x_3 >= 4, x_4 = 9, e_4 = 0, x_5 = 9. The SAME h_5 = 1 then gives e_5 = 1 and x_6 = 0.

The row6 growing emission is now x_7 = x_6 % 10 + h_6 = h_6. Since h_6 is an actual bit, x_7 <= 1. Row7 has low10 = 1; hence
x_8 = (x_7 + 1) % 10 + (x_7 + e_7) % 10
    = 2*x_7 + 1 + e_7 <= 4.
Adding e_8 <= 1 gives x_8 + e_8 <= 5. This contradicts h_8 = 1. Therefore the real h_3 is one.

The proof does not replace any upper cut by an independent witness. The abstract row core derives every bit bound and every emission from the actual R/W pair. Its arithmetic is isolated from numeral iterPairs elaboration.

## Exact remaining classification obligation

When the three neighboring coefficients and the low-cut array are retained, an actual continuation must satisfy the sharper escape disjunction
h_2 = 1 or h_3 = 1 or h_4 = 1 or h_5 = 0 or h_8 = 0.
The new public theorem formalizes the central conditional form: retaining the other four cuts forces h_3 = 1.

The current published incoming and forward suppliers do not state these five index-10 cuts as a complete classification. In particular, this endpoint is not a proof that initial Q 9 = 16 is impossible. A general classification must still derive which of the displayed neighboring-coefficient, low-cut, and upper-cut alternatives occur from that initial coefficient and the existing canonical profile. No failed local-nine invariant is assumed.

## Verification scope

35 fresh author checks validate the complete single-insertion forward/inverse, unchanged earlier declarations and audit prefix, all three full public type/example pairs, exact actual-row argument order, explicit source and audit axiom commands, and original import/resource options. These are static author checks, not native acceptance or independent review. All source and audit bytes are bound to the actual paired commit.
