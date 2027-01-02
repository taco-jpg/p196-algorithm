# A genuine anti-cap growth-reset source ending in two flat palindrome clocks

This is a scoped exact all-s obstruction for a structurally selected inverse-grammar subfamily, not a classification of the universal growth-epoch map. It is separate from the existing scalar head/carry-count counterexamples. Provider: verified universal growth-reset/inverse grammar review main 1448e2594473eb169297b7f82c590d963f93ccce.

Let s>=3, T=10^s, and write ordinary decimal digit words MSD-first. Consider the reduced quotient D=9^s 1 0^s. Its true inverse grammar is accepted: each outer mirrored reduced pair (LSD-first) is (0,9), carrying the fixed true growth cut01; the center1 is odd and has h=1 as required. It is not merely an arbitrary accepted width-M quotient: the literal finite root

  N=9^s 5 0^s =10T²−5T

has exactly the required original raw exterior q=9 repeated, true raw center10, actual low carry0 until the center and carry1 thereafter to the most significant digit. Its actual first addition grows:

  reverse10(N)=6T−1,
  Y=10T²+T−1 = 10 | 0^s | 9^s.

Y has true width2s+2, endpoints1 and9. Reversal gives 100T²−100T+1, so the next actual growth is

  N0=step(Y)=110T²−99T=11D.

Indeed D=T(10T−9), and C=110T−99 is the true ordinary palindrome `10 9^(s−1) 01`. Thus N0=T C, width2s+3, trailing s zeroes and positive leading1. Its ordinary literal reversal is C, not padded up to the source width as a new actual width.

The next two **flat** original clocks have exact three-block words:

  N1=step(N0)=(T+1)C=110T²+11T−99
    = 110 | (10)_s | (T−99)_s.
  reverse10(N1)=110T²−990T+11,
  N2=step(N1)=220T²−979T−88
    = 219 | (T−980)_s | (T−88)_s.

The padding subscript is exactly s. For s>=3, (T−980)_s=9^(s−3)020, (T−88)_s=9^(s−2)12. Consequently the complete ordinary word of N2 is

  21 | 9^(s−2) | 020 | 9^(s−2) | 12,

a literal palindrome, before any next growth. All rows have actual widths 2s+1, 2s+2, 2s+3, 2s+3, 2s+3, calendar GGFF. N, Y and N0 are manifestly nonpalindromic by differing endpoint digits; N1 has endpoints1,1 but its reversal differs by1001T−110>0. Thus this finite root realizes the growth-reset quotient and genuinely terminates at its next two flats, not an unreachable inverse grammar word. For s=3, 9995000→10000999→109901000→110010901→219020912.

Exact Lean source AntiCapCollapse.lean (blob 2b0d62dd50bf7280c0e3915a333670a8109799b2) uses MSD-first list value and reversal and proves the all-parameter two-growth sums, quotient identity, two-flat sums, true word-length identities and palindrome list result. Local strict Lean4.19.0 stdin compile exit0, all eight printed endpoints use only standard axioms (or subsets). Independent official kernel check pending. Original decimal operation adapter is the explicit physical digit-word argument above, not a separate imported original-semantics theorem. No other center digit or parameter grid examined, no recurrence or all-time claim.
