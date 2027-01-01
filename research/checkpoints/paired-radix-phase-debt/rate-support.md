# Rate-support restriction and exact source-to-profile decoder

2026-12-31 Pacific. Companion to [paired absolute radix debt](README.md). PAPER / exact arithmetic controls; no Lean-kernel check and no existence claim.

## Active source speeds are constrained before any assumed raw return

Consider any genuine infinite decimal orbit with a T-periodic actual growth clock having G growths per block. Consider arbitrary moving ordinary-pair intervals contained within the actual half-width, with the exact re-cutting contributions included as in README. For a fixed phase r and block k, b_(kT+r)<=Gk/2+C for a fixed C (the actual initial half-width and finite phase offset). The absolute sources u and v in X'=A X+u, Y'=B Y+v obey:
* u is integral and |u|<=C'10^(Gk/2).
* v belongs to 10^(-floor(Gk/2)-C'') Z, and |v|<=C'''.
These follow directly from the actual finite integer/rational coordinate bounds and the fixed one-step multipliers, even for re-cutting across non-nine symbols.

Suppose at that phase the net source has a finite exponential expansion u_k=sum_s a_s 10^(sk), v_k=sum_s b_s 10^(-sk), allowing any integer s, with rational coefficients and distinct rates after grouping. Then every nonzero rate coefficient on EITHER side satisfies 0<=s<=G/2. This requires no hypothesis that the raw profile repeats or that the collar has bounded width.

Proof: for either sequence, isolate one exponential by applying the product of shift operators (S-lambda) over the other distinct bases. Its coefficients are fixed rational numbers with denominators powers of ten. For u, the isolated sequence is still in a fixed 10^(-C0) Z lattice and has magnitude O(10^(Gk/2)); thus a nonzero term with s<0 eventually falls below the smallest nonzero lattice value, and a nonzero term with s>G/2 eventually violates the bound. For v, the isolated sequence is still in 10^(-floor(Gk/2)-C1) Z (a fixed number of forward shifts changes only the additive constant), and remains bounded. A nonzero term with s<0 grows unbounded; one with s>G/2 decays below the minimum nonzero value of its lattice. Contradiction. Since the argument holds at every phase r, high-speed and negative-speed source components must cancel identically phase by phase, not merely over a complete temporal block. Distinct exponential rates cannot hide such cancellation.

In particular, adding the complementary exact reflected wall (drift G per block) to a stationary exterior cannot by itself create an indefinite center-speed source. Any actual nonzero net contribution of rate G>G/2 is excluded. A genuine role exchange must change the physical source histories, rather than merely summing two independently controlled cap recurrences. This is a necessary structural restriction, not a theorem excluding variable-time non-exponential histories.

## Exact constructive decoder

Given a candidate rational pair X,Y recovered from the joint source formulas, and a padded width n, reject unless X is an integer and 10^nY is an integer. At the first raw digit write e=q_0-9 in [-9,9]. Necessarily
    e == X mod 10
    |10Y-e| < 1.
The latter follows because the remaining finite reciprocal tail has magnitude <=9 sum_(i=1..n-1) 10^-i <1. There is at most one candidate e: two integers meeting the strict reciprocal inequality differ by at most 1, but identical residues modulo 10 would force equality. Replace (X,Y) by ((X-e)/10, 10Y-e) and repeat. Accept precisely when n digits were recovered and both remaining values are zero. By reversing these equations the accepted finite profile realizes both original scalars exactly. This is a deterministic complete decoder for the bounded raw-coefficient profile, not an assumption of ordinary decimal canonical digits.

For a single moving component, recover X,Y by the finite source block formula and decode. For several rates, apply the two simultaneous integer divisibility filters from README, sum the reconstructed components at each parameter, then decode the joint pair. A proposed physical recurrent template still needs a genuine head (global clock), actual center/terminal, local port and delay compatibility, and an all-parameter carry/safety verification; decoding alone does not establish any of those.

The included decode_and_filter.py provides exact Fraction arithmetic for the source reader, decoder and arbitrary T,G denominator filter. It recovered 12,000 independently generated raw profiles of widths 1..80, rejected all 12,000 corresponding half-integer X perturbations, and recovered the exact padded P29 exterior from the independently reconstructed rational pair. The latter is only a positive local arithmetic control; no assertion of a complete P29 center. The file reproduces the T11,G4 and T24,G6 divisibility values.

No actual all-time nonpalindromic positive finite seed has been found. The original problem remains open. Lean executable unavailable, and no formal proof claim.
