# Two explicit regular-r6 five-layer families

## Status and scope

Complete Lean source is preserved as ef7a8cc93d17689a6b401b0bfd616895daa65645 (40,054 UTF-8 bytes, 935 split lines). It has one import, P196.Foundations.LychrelDigitSums, and one audited endpoint, regular_six_five_layer_families. Source/API peer review is requested; no Lean invocation or native acceptance is claimed.

This is the precise finite-model certificate authorized after root's reuse query 7126. It constructs two spatial families of complete admissible coefficient words with five actual edges. It does not assert actual196 membership, a temporal cycle, a first-hit property, a low final canonical digit row, or an additional incoming edge.

| Parameter | Marker j | First width | Later five widths | Target actual mask |
|---|---|---|---|---|
| b=false | 9+2*n | 30+4*n | 31+4*n | 01010 (mask10) |
| b=true | 12+2*n | 36+4*n | 37+4*n | 10101 (mask21) |

The five terminal carries are exactly 1,0,0,0,0. All six words are defined explicitly by their complete left half and reflection, with the five odd-width middle coefficients supplied literally.

## Exact fixed paths and the alternate odd base

The initial partials e0324fe997e6169126ebb656093d2a0c2674c355 and 3f345daca9afe732ce2a8fa0dd17c1832c80b8fd are preserved. The final odd base uses root's exact alternate witness 35cf5e60b685ea3ebfcd1a26467150ce72920c6f: only the symmetric second coefficient of the earliest growth source changes from 1 to 10. Its first coefficients are now 10,10,18. Every downstream word is unchanged.

The necessary fixed-table changes are exactly:
- earliest odd-base half coefficient1: 1 to10;
- its low cut2: 0 to1;
- its high cut1: 0 to1;
- its delay entries1 and2: 0,2 to1,1.

These five numeric entries occupy four source table lines. The table update was derived again from the complete forward carry recurrence, and the six resulting base words match root's alternate data exactly.

The earlier 10,1,18 base still has the five stated downstream edges. The separate source be2c8f0ab9e5c1969882fe4f3014ea721692a2b1, independently reviewed in 53df4a0ac409a9a1a607edd435a06590f8188e39, excludes that prefix as a successor of an additional admissible word of width at least three. No claim about an additional predecessor of the new 10,10,18 base is made.

## Specific insertion

Let k be 15+2*n in the odd-marker family, or 18+2*n in the even-marker family. The insertion cut is6 or4 respectively. Each complete left half is its fixed prefix, followed by2*n new coefficients, followed by its fixed suffix.

The earliest growth source inserts repeated9,0 pairs. Each of the other five rows inserts repeated9,9 pairs. Reflection inserts the corresponding right half, so every added pair increases the complete width by4.

All low/high carry pairs are constant during the insertion. In row order0 through5 they are:

| Family | Carry pairs at the insertion cut |
|---|---|
| b=false | (0,0),(0,1),(1,0),(0,1),(1,0),(0,1) |
| b=true | (0,0),(1,0),(0,1),(0,1),(0,1),(0,1) |

Only the growth delay alternates0,9,0 across each pair. The source verifies those literal recurrences and emissions with ordinary decide over the two fixed Boolean choices and finite row/position ranges. No general state graph or inverse enumeration is imported into Lean.

The unchanged fixed certificates cover198 ordinary carry cells,24 loop carry cells,165 ordinary emissions,20 loop emissions,10 centre emissions and33 growth-delay updates. Separate bounded JavaScript arithmetic checked exactly those fixed identities and the two bases plus one insertion per base. That data is 9a3b4e734e9b143deb7b237cd50007f301449423. These checks are supplementary literal arithmetic, not kernel verification.

## Foundation reuse and complete physical joins

The sole accepted API source is Foundation8a865176625283648a8a20dd2411ed77670eb0a2.

1. The private splice map fixes every cut up to the insertion, holds it constant through the inserted interval, and shifts the suffix by2*n. Its endpoint lemmas explicitly include n=0.
2. The coefficient and trace recurrences split into the original prefix, inserted interval and shifted suffix. Original and inserted cases use only the fixed literal certificates.
3. even_folded_trace_sound and odd_folded_trace_sound identify the complete proposed low/high traces with the actual forward DecimalDigits.carry. No inlet is chosen independently.
4. The initial growth delay equals extended row width (width-i) at every closed cut i<=k. At cut0 it is the actual terminal carry1. At each later cut, folded_delay_update identifies the delayed reflected output.
5. folded_emission_overflow and folded_emission_no_overflow prove every left-half emitted coefficient. even_center_overflow and odd_center_no_overflow handle the exact central position.
6. NormalizationBridge.admissible_next supplies the symmetry of the actual emitted row. This extends the verified left half and centre to every position below the exact successor width.
7. The public endpoint records every one of the five actual nextWidth equalities and every complete finite nextColumns equality. The intermediate rows are explicit; no exponential nested evaluation or numeric-value-only join replaces these edges.

The complete closed-cut/transition partial455583ab80c54e67c83e970690f6ddbd1cd13f3b is also preserved. The final target proof extends it without changing that prefix before the namespace end.

## Complete target

RegularSixFamilyTarget retains p0=18, p1=0, all9 coefficients on[2,j), pj=14, and:
- p(j+1)=3+9*carry p(j+2);
- p(j+2)=4+9*carry p(j+3);
- p(j+3)=1+9*carry p(j+4);
- p(j+4)=8+9*carry p(j+5);
- p(j+5)=5+9*carry p(j+6);
- p(j+6)=6.

It additionally fixes the five SAME actual carry bits to the displayed mask. The public width is2*j+13 and the target is admissible, so these data specify the entire word, including its right reflection. No new mod11 proof is included; the separately reviewed RegularSixModEleven module owns that obligation.

## Prior-work boundary

The accepted-source lookup8b02fedb1e689941dbba7c409d548cee7b426cd8 and full API record68aa4365017d76e580333b21cef3cd00908c8cd6 identify the existing PaperX07Renewal pump_run/pump_numeric interfaces. This source does not reprove a generic pump or route replacement theorem. It certifies only the two supplied literal paths and one fixed two-symbol insertion using already available Foundation trace-soundness APIs. The862-state exploratory graph is not formalized or cited as a theorem.

## Exact source delta

Reversible record50f3b850773b0afce6233a9f4945c1e28e25edb4 proves that removing the later extension and reversing the four literal lines plus two explicit trace-width argument conversions reconstructs partial3f345 byte-for-byte. The width conversions apply the already proved equality in the symmetry arguments of the two Foundation trace calls; they introduce no hypothesis.

Exact public type record:4e53369b37f093fdf1449db2c570d5002f67d28d.

All artifacts were created as immutable Git blobs and read back exactly. No active source tree, controller, workflow, ref, payload, native gate or accepted module was modified.
