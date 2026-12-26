# W38 cell report: rooted phase-0, U=(9,16,2), odd centre

**Current review status (2026-12-23): the midpoint-only centre reduction and derived post-gate counts below have been corrected.** The original 12,470-junction computation is preserved. The all-centre/all-width conclusion and final historical redirect require review of the separate carry-cone argument. The corrected algebra is registered in [PaperMod11](../../../../lean/registry.d/digit-carry/charges/folded-words-mod11/Mod11.json), specifically [folded_odd](../../../../lean/P196/DigitCarry/Charges/FoldedWordsMod11/Words.lean).

**Status: finite representative computation complete; claimed all-width reduction requires proof review.** **Label: COMPUTED**, with an unformalized paper claim about arbitrary centres and independent q,k>=20. The historical EXHAUSTED-NONE conclusion is qualified below; no counterexample to that conclusion is asserted by this review.

## Scope

Use the canonical phase-0 root B (length 34) and W (length 9) from calculation/boundaries/periodic-lattice-centres/data/lat_p12m9.txt, with overflow clock g=(100010001000)^10. The exact words are:

- B = (10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,8,12,17,10,4,6,4,0,5)
- W = (5,18,4,8,1,15,4,0,5)

Fix the exact oriented inner word U=(9,16,2), junction length |J|=3 or 4, and any legal palindromic odd centre C of length 3, 5, 7, 9, 11, or 13. Coefficients are in 0..18, and an odd-length centre has an even midpoint so a canonical decimal source exists. The intended all-width claim is for independent q,k>=20; the recorded code checks and proof gap are separated below.

**Original paper claim, requiring proof review.** No member of this cell preserves the rooted B W^q prefix after 120 genuine reverse-and-add steps. Therefore no fixed point or cycle of the 120-step epoch seam map exists in this cell, regardless of the centre's outer coefficients. This is a cell-local exclusion only; it does not rule out another U orientation, even centres, longer J, another root phase, or a moving seam.

The finite screen and selected symbolic controls below do not by themselves establish this claim for every independent q,k>=20 and every legal C. In particular, the report's 30-overflow argument does not supply the required multi-step dependency bound. This is a gap in the given justification, not a demonstrated counterexample to the claim. The J congruence filter also concerns uniform complete-template returns; it is not by itself a certificate that every discarded J fails the weaker prefix-only predicate at each single width.

## Exact search-space accounting

Let A(X)=sum_i (-1)^i X_i (LSD-first). Here A(U)=9-16+2=-5 = 6 (mod 11). The odd-centre gate concerns the complete alternating sum A(C), not only its midpoint. If C=D ++ [c] ++ reverse(D), the registered identity `PaperMod11.folded_odd` gives A(C)=2*A(D)+(-1)^|D|*c. For example, the legal centre [1,0,1] has alternating sum 2. The original assertion that the mirrored terms cancel, and its resulting forced-midpoint description, were incorrect.

The necessary uniform-return gates are A(C)=6 (mod 11) and 2A(J)+(-1)^|J|A(C)=0 (mod 11). Conditional on A(C)=6, the recorded junction congruences remain A(J)=3 for |J|=3 and A(J)=8 for |J|=4. The historical screen enumerated the stated 626+11,844=12,470 junction representatives. Its recorded outputs and controls are retained; this correction is not a rerun or a new certificate of the all-width carry-cone argument.

Before these gates there are 137,180 junction words and 496,595,400 legal odd-centre words, giving 68,122,956,972,000 raw pairs. The original post-gate figures 49,659,540 centre words and 619,254,463,800 pairs came from the incorrect midpoint-only reduction and are retained here solely as superseded provenance. A corrected centre census must use the full alternating sum; no replacement count is asserted here. The first-mismatch histograms below describe the existing 12,470-J screen. Review its all-centre/all-width lifting argument separately before treating the entire target as established.

## Recorded all-width argument and proof gap

The one-step carry-reset fact is valid: a coefficient different from 9 makes the binary carry transfer constant, and a complete block containing such a coefficient resets the incoming carry in that normalization. This does not bound the distance of an influence after 120 successive pairword updates by the number of overflows. Boundary effects can advance during non-overflow steps as well.

The original argument counted the 30 overflow shifts as a 30-position light cone, then compared that number with the quoted root/centre distances at q,k>=20. That inference is not justified by the reset observation. The existing [T12 derivation](../../../certificates/pumping/clock120-paired-insertion/NOTES.md) gives the next known rooted-prefix length as m-1-rR+gamma and the two interval fronts as a+1+rL and b-1-rR+gamma. Its phase-by-phase calculation records W loss 91 and, for this orientation U=(9,16,2), junction/centre losses 152/121. Those are bounds in the arbitrary-carry-port model, not claims that every extremal difference is physically reachable. They show why an additional argument is required before a 30-overflow alignment count can be used as a dependency radius.

The existing [T12 insertion theorem](../../../../results/certificates/pumping/rooted120-two-band-insertion.md) has the stated domain q>=14,k>=100. At k=20 the U band has only 60 coefficients, so that theorem's protected U cut 165 coefficients into the band and its separated-cone premises are unavailable. It therefore does not, as stated, certify W38's k>=20 threshold. A sharper W38-specific reachable-state argument or an exact certificate could still establish a claim in that smaller range; neither is supplied by the current screen or reset-signature check.

The actual R30 calls in [verify_examples.py](verify_examples.py) use qmin=kmin=512. The 18 reset-signature traces cover only three specified J words and six sparse centre fixtures. They record repeated run words and q/k coefficients, but not a universal quantification over every J or centre, nor a geometric bound for q,k>=20. The full [R30 checker](../../../certificates/affine-runs/two-band-return-checker/parametric.py) preserves the chosen lower bounds in its nonnegativity and interval-ordering checks; its conclusions cannot be lowered from 512 to 20 without a separate argument.

The completed finite J screen, the selected q,k>=512 symbolic mismatches and their reproducibility remain useful evidence. The claimed arbitrary-centre, independent-q/k exclusion requires a corrected proof with explicit bounds before it can be treated as an established all-width result.

## Exhaustive result

screen.cpp enumerates all 12,470 J words with the stated J residues, fixes C=[0,16,0], and performs the exact 120 ordinary digit-array transitions at the four diagonal widths (q,k)=(20,20),(40,40),(80,80),(160,160). It does not enumerate arbitrary centres or all independent width pairs. At each of these four recorded widths:

- 12,470 / 12,470 have the exact overflow clock (1000)^30 (30 true overflows);
- 0 / 12,470 preserve B W^q;
- 0 / 12,470 return to B W^q J U^(k+5) C reverse(...);
- all 12,470 first mismatches occur strictly inside W9, at absolute coefficient index 9q+c, with c in {9,10,11,12,13,14,15,16,18,19}.

The relative-to-cut histogram is identical at all four widths:

| First mismatch offset relative to W9/J cut | J count |
|---:|---:|
| -25 | 123 |
| -24 | 283 |
| -23 | 5,909 |
| -22 | 4,921 |
| -21 | 570 |
| -20 | 557 |
| -19 | 53 |
| -18 | 44 |
| -16 | 5 |
| -15 | 5 |

Independent Python-bigint and fresh-buffer digit-array engines are reported to agree on 72 controls: three specified J words, six sparse centres (all non-middle coefficients zero), and the four diagonal widths q=k=20,40,80,160. These are fixture checks, not enumeration of every legal centre of those lengths.

At qmin=kmin=512, the R30 symbolic calls report mismatch 9q+11 for J=[3,0,0] and J=[0,0,0,3], and 9q+12 for J=[0,0,3], with C=[0,16,0], the exact clock and odd-pair guards. For J=[3,0,0], further calls use one sparse fixture for each centre length 3,5,7,9,11,13. Their parameter-uniform scope is those fixed words and q,k>=512. Equality of the 18 sampled reset-signatures does not establish the all-J/all-C reduction or the lower threshold q,k>=20.

## Reproduction

From repository root, run:

    g++ -O3 -std=c++17 -Wall -Wextra -pedantic calculation/boundaries/p12-m9/phase00-u9-16-2-corrected/screen.cpp -o /tmp/w38-screen
    /tmp/w38-screen
    python3 calculation/boundaries/p12-m9/phase00-u9-16-2-corrected/verify_examples.py

**Redirect for the swarm:** preserve and reuse the completed fixed-centre J screen and selected symbolic controls; do not repeat them as new research. The remaining W38 task is the stated all-width/arbitrary-centre proof gap or a precisely weaker justified conclusion. No conclusion about another U orientation, parity, wider/moving seam or global decimal existence follows from these records.
