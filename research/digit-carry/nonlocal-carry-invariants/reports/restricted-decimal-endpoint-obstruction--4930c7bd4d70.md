# Obstruction for actual reverse-add endpoints in a restricted digit alphabet

No positive decimal orbit of original reverse-add can have, at every sufficiently late clock, actual leading digit in {1,9} and actual units digit in {0,1,8,9}.

Let H be the actual leading digit, U the units, and q0=H+U. At a genuine growth G, the next leading digit is1 and the next units digit is q0 mod10. At a non-growth F the next leading digit is q0 plus its inward high carry bit, and the next units digit is q0 mod10.

The only cases in the specified alphabet are:
- H1,U0: q0=1, F; remaining in the alphabet forces leading1, units1; that state has q0=2 and immediately exits.
- H1,U1: exits next (F, units2).
- H1,U8: q0=9; G leads to H1,U9 (doomed below), whereas F leads to H9,U9.
- H1,U9: G leads to H1,U0 (already doomed).
- H9,U0: q0=9; F leads to H9,U9, G to H1,U9 (doomed).
- H9,U1: G leads to H1,U0.
- H9,U8: G exits next (units7).
- H9,U9: G leads to H1,U8.

Consequently the only indefinitely viable endpoint sequence would alternate (9,9) and (1,8), i.e. G,F alternation with raw head q0=18 and9 respectively. This too is impossible once there are at least two ordinary folded pairs, as eventually occurs on any positive infinite orbit (the integer increases strictly).

At a G source q0=18, the next ordinary head is9, and next second raw pair sum is q1'=8+h1+((q1+1) mod10). To permit F immediately afterward, its inward high carry must be0, hence q1'<=9. Therefore q1' is8 or9. For that F source, q0'=9 and low carry entering the second pair is0. If q1'=8 then the F output q1''=16 or17. If q1'=9 the inward high carry into that pair must also be0, giving q1''=18. The following G thus has q0''=18 and q1''>=16, giving inward high carry1 at its exterior. Its output has q0'''=9 and q1'''=9+((q1''+1) mod10)>=16, so the next actual clock is G, not F. Contradiction.

Applications: the nonnegative ternary quotient9 (N=9K with decimal digits K∈{0,1,2}) has multiplication carries 0/1, hence actual leading digit1 or9, units0/9/8. The balanced signed-ternary quotient11 (N=11K with signed coefficients of K∈{-1,0,1}, leading1) multiplies by the polynomial 1+10; the raw product coefficients are in[-2,2], normalization borrows0/-1, leading top position1 or0, and in the latter case the preceding digit is9. Its actual leading is therefore1 or9, units9/0/1. Even allowing arbitrary switching between these two quotient representations does not evade the endpoint obstruction. Every arithmetic detail for the individual representations has standalone immutable source evidence (ternary9 efd9d5b5c4e8e140ecd5c955c2682f055febdb4e; signed11 43e9e7c2d71689a1efa9d1eb517c5b9879dbf94f), but the theorem above already handles both simultaneously.

This is a restricted alphabet impossibility only, not a proof of Lychrel existence, and not a no-go for unrestricted decimal reverse-add or other quotient representations.
