# Existing five-row odd-gap-eleven centre restriction

The existing finite profile fixes the second predecessor's true middle coefficient to **4** and the third predecessor's true middle coefficient to **2**. The separate centre14-to-centre16 three-layer canonical-fibre witness cannot satisfy this complete five-row physical profile. This does not invalidate the three-layer witness itself.

The physical hypothesis is exactly `4 <= m`, `m % 2 = 1`, `L = 2*m+11`, `FivePhysical L q`, the original `(m+4)`-column B prefix, and binary current columns throughout the full width. `physical_odd_gap_eleven_profile` retains the same `q` and both actual middle transitions. The actual196 wrapper retains the complete previous record, the original105 clock, and the same selected `f,g,u,v`.

## The common cut and each row's own midpoint

| Row | Selected column function | Own width | True middle | At m+4 | At m+5 |
|---|---|---|---|---|---|
| D | columnSum d L | 2m+11 | m+5 | 11 | 0 |
| E | columnSum e L | 2m+11 | m+5 | 5 | 10 |
| F | columnSum f L | 2m+11 | m+5 | 12 | 4 |
| G | columnSum g L | 2m+11 | m+5 | 6 | 2 |
| U | columnSum u (L-1) | 2m+10 | central pair m+4,m+5 | 10 | 10 |
| V | columnSum v (L-2) | 2m+9 | m+4 | 14 | 5 or14 |

For D/E/F/G, the singleton middle coefficient is twice the selected central digit: the digits are respectively0,5,2,1. U's two central digits have sum10; their separate values are not fixed here. V's true middle coefficient is14, hence its selected middle digit is7. **The fifth entry5 or14 at common indexm+5 is an offset coefficient, not V's centre.** Its own-width reflection index is `(2*m+9)-1-(m+5)=m+3`.

## Exact retained finite alternatives

Both cases in `oddElevenColumns` have prior inputs `[5,12,6,10,14]`. Their only difference is the fifth predecessor's prior and following state. `OddElevenCentreProfile` requires

```lean
centreXs = [10,4,2,10,
  if (s.getD 4 (initial 1)).low=0 then 5 else 14]
```

The first fifth-state case is `s[4]=<1,0,1,6,true>`, with following state `<1,1,0,4,true>` and following input5. The other case is `s[4]=<1,1,1,5,true>`, with following state `<1,1,1,5,true>` and following input14. The other four prior/following states agree. Exact Lean constructor text is preserved in `source_api.json`.

The wrapper supplies `centreXs = fiveInputs q (m+5)`. The complete definition of `fiveInputs` is `[q 1 i,q 2 i,q 3 i,q 4 i,q 5 i]`. Thus zero-based list indices1 and2 refer to the same F/G rows and their true midpoint. The U low/high port equality holds at its even midpoint because `(L-1)-(m+5)=m+5`. The V port equality crosses its earlier odd midpoint because `(L-2)-(m+5)=m+4`; it does not replace either actual carry port.

## Exact scope of the exclusion

The full second-fibre centre14 branch and the third-fibre centre16 branch are excluded when all the physical hypotheses above hold. The restriction does not apply to an arbitrary three-layer canonical fibre without that five-row history, nor to every m or width. Restricting the second fibre to centre4 does not prove complete-word uniqueness. It leaves the remaining deeper-history obligation visible.

The original `actual_nonfull_B_odd_centre_refinement` takes `105 <= t`, the supplied current canonical row, overflowing carry, the next palindrome, and the supplied `NonfullBAt`. It destructs the retained parity tuple once, returns that whole record, and adds the conditional odd-gap-eleven profile on exactly `selectedColumns L d e f g u v`. No row or clock is reselected.

## Provenance and admission

`source_api.json` contains all four complete source identities, the exact definitions and public headers used above, and the literal two-case profile. Their full bodies are saved at the original project paths. All local byte counts, SHA-256 and Git blob identities match. The e085 refinement file route returned404; its exact immutable Git blob read succeeded.

`BFiveOddElevenCentre` is the saved original J3 full2/four-action accepted finite supplier. No finite check or accepted proof was rerun. `BNonfullOddCentreRefinement` and `BNonfullGapParity` remain selected uncompleted J targets in the saved partial109 context. The selected PhysicalGap source has three passed actions and a failed full6 audit, with corrected-audit continuation separate. This source/API note promotes no admission status and authors no new theorem.
