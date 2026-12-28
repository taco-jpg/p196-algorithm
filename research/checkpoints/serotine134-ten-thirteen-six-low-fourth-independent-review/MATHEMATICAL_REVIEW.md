# Independent mathematical/source review

## F01 — Exact actual exclusion scope

The only public endpoint excludes a canonical orbit196 row [10,13,6+9*b,4+9*c] at width at least5 for both original binary b and c. It does not assert that such a row occurs, exclude smaller widths, or resolve P196.

## F02 — Complete folded cell equations

Every new scalar consumes the full NgCell conjunction: x≤18, binary next carries, both quotient equations and the exact output equation. This retains the x=9 wrap boundary instead of replacing it by an unchecked affine formula.

## F03 — First low-fourth scalar

For low1/highb/output4+9*c, the quotient/output equations force x=1+10*b+5*c, next low=b and next high=1-c. The possible x=9 boundary has a different output and is excluded by the same equations. Both c branches remain present.

## F04 — Second low-fourth scalar

For low0/high0/output1+10*b+5*c, high0 forces x below10 and hence next low0. The parity equation yields x=5*b+3*c and next high1-c. The c=0 odd outputs and c=1 even outputs are both retained.

## F05 — Product in the final carry

For low1/high0/output5*b+3*c, the full equations give x=2*b+c, next low0 and next highb*c. The b=c=0 input has output0 while the output equation is positive, so that cell is inconsistent; its implication is valid without introducing a spurious witness.

## F06 — Three growth alternatives

The unchanged [10,13], [5,6,high third] and [2,13] growing obstructions apply at their exact respective source rows. Their premises are supplied from the current output joins; the second source third13+4*b meets the retained high-third lower bound.

## F07 — First predecessor and carries

The first nongrowing profile is [5,6,13+4*b,1+10*b+5*c], low[0,0,0,1,b], high[0,0,1,b,1-c]. Its fourth cell uses the exact previous low1/highb carries, and every subtraction index is normalized before assembly.

## F08 — Second predecessor and carries

The second SAME nongrowing row is [2,13,6+2*b,5*b+3*c], low[0,0,1,0,0], high[0,1,0,0,1-c]. Original b/c parameters pass through unchanged; no new bit is existentially substituted.

## F09 — Third predecessor and carries

The third SAME nongrowing row is [1,6,13+b,2*b+c], low[0,0,0,1,0], high[0,0,1,0,b*c]. The product is preserved exactly in the high fourth carry; the terminal fourth value is at most3.

## F10 — Actual clock transport

Each predecessor is obtained from the exact retained Canonical orbit196 witness. Positive clock is established separately for d, then p, then q. The chain reaches the same r at (((k-1)-1)-1), with all four output-column joins inherited from the preceding retained witness.

## F11 — Width transport

Each local source length equals the current W by nextWidth and its actual zero terminal carry. Substituting L, J and M retains W≥5 for all three actual rows and for the final incoming-bound call. No width-overlap or zero-clock boundary is discarded.

## F12 — Terminal contradiction on the same row

The b=0 branch has actual r third13 and fourthc≤1, contradicting the retained fourth lower bound7. The b=1 branch has actual r third14 and fourth2+c≤3, contradicting lower bound8. Both calls use the same hcanR, W and nested clock.

## F13 — Complete API and imported audit

The complete raw public type is277 UTF-8 bytes and269 characters; its trimmed form is271 bytes. The audit repeats it literally and applies all13 named arguments in order. All four complete type maps and the numeric one imported endpoint match.

## F14 — Current compatibility and scope limit

The current source uses only the two accepted imports, ordinary by_cases/False.elim and Std arithmetic tactics. The three new scalar case splits concern theorem parameters, not let-bound carries. No concrete source objection was found; parsing, elaboration, kernel acceptance and printed axioms remain unobserved.

## F15 — Literal utility custody and reviewer role

All27 complete utility declarations match the exact f133 donor after the documented trailing-newline pin convention. All seven changed bodies match the full declared delta followed by its explicit rename_map. R134 authored the earlier donor source; this participation is disclosed, and its prior Root genuine is reused without new mathematical credit or suite replay.

The author’s saved12-case/912-state diagnostic is documentary evidence only and was not executed in this review. The review’s current checks are source/API/custody checks; no native or opaque action occurred.
