# Task41 complete source/API review

## Result 和 scope

The complete current Task41 source 和 original audit preserve the stated obstruction 和 selector. The first endpoint excludes an actual canonical orbit196 row of widthW>=5 with prefix[10,13,7,9]. The second takes Task39's complete same-history frontier, retains every field, 和 adds only a=0. This is a source/API assessment; Lean compilation, object replay, imported native audit 和 observed axioms remain pending. [Current source](https://github.com/taco-jpg/p196-algorithm/blob/a62684e5bf7fdaebcc7e460a79d0b818289fa956/research/checkpoints/actual196-ten-thirteen-seven-nine-return-obstruction/sources/TenThirteenSevenNineReturnObstruction.lean.txt); [original audit](https://github.com/taco-jpg/p196-algorithm/blob/a62684e5bf7fdaebcc7e460a79d0b818289fa956/research/checkpoints/actual196-ten-thirteen-seven-nine-return-obstruction/sources/ImportedAudit.lean.txt).

## Three nongrowing predecessor rows

| Witness | Actual clock | Width | Prefix | Low carries0..4 | High carriesW..W-4 |
|---|---|---|---|---|---|
| p | k-1 | W | [5,6,13,14] | [0,0,0,1,1] | [0,0,1,1,0] |
| q | (k-1)-1 | W | [2,13,6,7] | [0,0,1,0,0] | [0,1,0,0,0] |
| r | ((k-1)-1)-1 | W | [1,6,13,3] | [0,0,0,1,0] | [0,0,1,0,0] |

These are actual predecessors of the original row, chosen successively by canonical predecessor representation. Each local profile consumes all four output coefficients from the same full join. Each NG total carry0 gives nextWidthL=L, preserving originalW; the source substitutes only this width identity. It then renews the positive-clock argument on the same canonical row. [Complete obstruction proof](https://github.com/taco-jpg/p196-algorithm/blob/a62684e5bf7fdaebcc7e460a79d0b818289fa956/research/checkpoints/actual196-ten-thirteen-seven-nine-return-obstruction/sources/TenThirteenSevenNineReturnObstruction.lean.txt).

## Growing alternatives

Before using NG equations, each profile rules out growth with a complete literal Task30 helper. Growing output[10,13] forces source outer9, lowcarry1=0 和 reflectedcarry1=1. The second emission then equals a residue below10, contradicting13. Growing output[5,6] forces source outer14 和 second1+9a; the third reflected residue is at most2, so a third output of13 contradicts the bound11. Growing output[2,13] gives source outer11 和 second reflected residue at most2, again limiting the output second to11. Thus no growing predecessor, with its potentially smaller width, is silently discarded. [Literal Task30 donor](https://github.com/taco-jpg/p196-algorithm/blob/f29f68e27175b4a3fd823970faae2830ba448ec4/research/checkpoints/actual196-ten-thirteen-eight-return-obstruction/sources/TenThirteenEightReturnObstruction.lean.txt).

## New scalar implications

The NG cell keeps both quotient equations 和 the exact emission:

`a=floor((x+l)/10), h=floor((x+b)/10), y+10(a+h)=2x+l+b`, with x<=18 和 binary a,b.

For (l,h,y)=(0,1,7), a0 would force x9,b1 through the reflected quotient, but emission17=19 would fail. Thus a1; then27=2x+b forces b1,x13.

For (1,1,9), a0 makes x<=8 while the reflected quotient requires x+b>=10, impossible. Thus a1; emission29=2x+1+b gives b0,x14.

For (1,0,13), a1 would force x9,b0, making emission23=19. Thus a0; emission13=2x+1+b gives b0,x6. The same high/low boundary excludes a1 for (1,0,7), while emission7=2x+1+b gives b0,x3.

These arguments establish uniqueness across every binary case without running a scalar census. The Lean source explicitly splits both a 和 b in every new cell lemma. The linked profile cells preserve all resulting carry bits, including the source13 reflected wrap in the first row.

## Terminal actual bound

After the three NG steps, r is canonical for orbit196 at the third literal nested clock 和 still has widthW>=5. Its first three folded coefficients are1,6,13 和 its fourth is3. The complete Task30 endpoint `actual196_one_six_thirteen_fourth_ge_seven` requires exactly those actual/canonical, width 和 first-three premises. Its conclusion7<=columnSum(r,W,3) contradicts the exact fourth3. No hidden clock or stronger width hypothesis is introduced. [Current repaired Task30 source](https://github.com/taco-jpg/p196-algorithm/blob/8c71b5b9163fae7428ad1f5730aec0255dab859c/research/checkpoints/actual196-ten-thirteen-eight-unused-binder-repair/sources/TenThirteenEightReturnObstruction.lean.txt); [original Task30 audit](https://github.com/taco-jpg/p196-algorithm/blob/f29f68e27175b4a3fd823970faae2830ba448ec4/research/checkpoints/actual196-ten-thirteen-eight-return-obstruction/sources/ImportedAudit.lean.txt).

Task30's current source differs from its original complete source by one inserted underscore in the private one_six_second_scalar binder. That helper is outside Task41's seventeen copied declarations. All four Task30 public declarations 和 all original imported types remain byte-identical. The current genuine repair authority is recorded separately from the original whole-source genuine; it is not inferred from a source hash.

## Exact full-parent selector

The second Task41 raw type is3329 bytes. Deleting exactly the ten-byte insertion ` ∧ a = 0` at the final conjunction recovers Task39's entire3319-byte raw type. The original nine callers, four canonical witnesses, all four actual clocks, four complete column joins, four widths 和 all low/high carry vectors remain literal. [Complete Task39 source](https://github.com/taco-jpg/p196-algorithm/blob/07df3596843e19739c31fcef5259f96af74bebba/research/checkpoints/actual196-ten-four-seventeen-one-return-frontier/sources/TenFourSeventeenOneReturnFrontier.lean.txt); [sealed whole Task39 review](https://github.com/taco-jpg/p196-algorithm/blob/9d390a7ca43c295edc61483a287ce8821b5dca0f/research/checkpoints/serotine134-ten-four-seventeen-one-return-frontier-independent-review/COMBINED_REVIEW.json).

The proof calls Task39 once, obtains its complete tuple, 和 returns the same tuple before discharging the added field. The original a<=1 plus a!=0 gives a1. On the retained oldest s, the parent prefix[10,4+9a,7,9] therefore becomes[10,13,7,9]. Its actual clock is the fourth nested predecessor clock 和 its width isW-1. Task39's W>=9 supplies W-1>=5, so the new actual obstruction applies to this same s. The proof never substitutes a locally compatible witness or a different clock.

The resulting a0 specializes the existing terminal row to[10,4,7,9], low[0,1,0,0,0] 和 high[1,0,0,1,1]. The statement keeps the complete parent payload 和 the named bit rather than replacing it by a reduced description.

## Interfaces, reuse 和 limits

Both endpoints have nine explicit callers. The raw types are223/3329 bytes 和 the trimmed forms217/3323. Both audit examples reproduce complete types 和 invoke the exact public theorem with all callers. Four full/raw source/audit maps 和 both diagnostic lists match; numeric imported count remains2. [Current API](https://github.com/taco-jpg/p196-algorithm/blob/3e3fa2e830bfcfc838a230597848b4c3a04cfa04/research/checkpoints/actual196-ten-thirteen-seven-nine-return-obstruction/API_BINDINGS.json).

The source contains26 declarations:24 private and2 public. Seventeen private bodies match both original 和 repaired whole Task30 sources exactly; seven new private declarations are the four scalar lemmas 和 three complete NG profiles. Foundation 和 Prefix are accepted imports. Task30 和 Task39 are direct source-reviewed, native-pending imports; their own dependency obligations remain separate from current source review. The author packet's earlier pending-genuine annotations are preserved, with current genuine overrides stated explicitly.

No candidate source/audit edit is requested. The author91 source checks, four finite scalar checks over304 valuations 和 twelve profile checks are attributed only as author evidence, without execution in this review. No original, log, archive or opaque body was read; no accepted proof, native process, workflow or ref action occurred. The obstruction has its exact width 和 prefix scope. The selector does not establish orbit occurrence, close unrelated Task40 branches, supply a global invariant, or solve P196.

## Current dependency review bindings

The complete current Task30 repair review is [18d790dce378f1ac9aa7e32f2bceb9e36cf7e31d](https://github.com/taco-jpg/p196-algorithm/blob/18d790dce378f1ac9aa7e32f2bceb9e36cf7e31d/research/checkpoints/actual196-ten-thirteen-eight-unused-binder-independent-review/COMBINED_REVIEW.json), sealed by 3f51931a2d36241936e66ea29014e3de0d0b137b. Its 97 current source checks 和 37 report-contract checks apply to source 8c71b5b9163fae7428ad1f5730aec0255dab859c with the unchanged original f29 audit. The historical whole-source 220 + 38 review remains attached to the original f29 source; it is not relabelled as approval of repaired bytes. Both source versions, the exact one-byte delta, the original audit, all four complete API maps 和 both report bodies are retained in this review's full inputs.

Task39's [current whole-source genuine report](https://github.com/taco-jpg/p196-algorithm/blob/9d390a7ca43c295edc61483a287ce8821b5dca0f/research/checkpoints/serotine134-ten-four-seventeen-one-return-frontier-independent-review/COMBINED_REVIEW.json) records 242 source checks 和 39 report-contract checks for the exact original 07df source/audit. Neither supplier's checker was executed again in this review. Their complete interfaces, current source bodies 和 actual report origins were checked directly. The transitive Task29 review remains the exact existing 59-check source/API review cited in the original Task30 report. All these mathematical suppliers remain native pending. The accepted Foundation 和 Prefix source authorities are reused without replay.

## Findings

### F01: Complete current source/API authority

The exact24041-byte source and4342-byte original audit were read in full. Both public proof bodies, all24 private declarations, both full imported types, all explicit arguments 和 both axiom-print lists are current.

### F02: Public types 和 arguments

The complete raw types are223/3329 bytes, trimmed217/3323. Both endpoints have exactly nine callers k W d hcanon hW h0 h1 h2 h3. Four full/raw source/audit maps are literal 和 numeric imported count is2.

### F03: Exact private donor slice

All17 copied private declarations match the complete original Task30 source 和 the current repaired Task30 source. The one-byte ha-to-_ha change lies in one_six_second_scalar, outside the copied slice. Author declaration framing 和 whole source origins are explicit.

### F04: Current supplier status

The current Task30 repair genuine is bound to source8c71 和 the original f29 audit, separately from the original whole Task30 review. Task39's sealed whole current review is bound to original07df source/audit. Historical pending annotations remain in the author packet, with current genuine overrides explicit. Both suppliers remain native pending.

### F05: Complete actual predecessor transport

The inherited helper selects the actual previous orbit, aligns canonical width via decimalLength_of_canonical, 和 aligns all folded columns via value_injective. Positive clock follows from the accepted2W<=k+7 bound with W>=5.

### F06: All growing alternatives rejected

Growing output[10,13] forces source outer9, lowcarry1=0 和 highcarry1=1, leaving output second a residue below10. Growing[5,6,13] forces source second1+9a, so its third output is at most9+2=11. Growing[2,13] has reflected second residue at most2, so its second output is at most11. Each contradiction precedes the NG cell calculations.

### F07: Four new NG scalars

With both quotient equations 和 full emission retained, the four cell solutions are(0,1,7)->(13,1,1), (1,1,9)->(14,1,0), (1,0,13)->(6,0,0), (1,0,7)->(3,0,0). Both binary branches are exposed. Direct algebra establishes uniqueness; no finite author census was rerun.

### F08: First SAME NG profile

The four connected cells for output[10,13,7,9] give[5,6,13,14], low[0,0,0,1,1], high[0,0,1,1,0]. Source13 at the third column retains both next carries1, 和 source14 at the fourth retains low1/high0.

### F09: Second SAME NG profile

The four connected cells for output[5,6,13,14] give[2,13,6,7], low[0,0,1,0,0], high[0,1,0,0,0]. Every later low/high port is supplied by the preceding cell of the same array.

### F10: Third SAME NG profile

The four connected cells for output[2,13,6,7] give[1,6,13,3], low[0,0,0,1,0], high[0,0,1,0,0]. The final fourth3 is an exact source coefficient on that retained predecessor.

### F11: Width 和 clock persistence through obstruction

All three selected predecessors are actual canonical orbit rows at k-1, (k-1)-1 和 ((k-1)-1)-1. Their total carries0 imply widths remainW; positive clock is renewed from each same canonical row. No growing-width alternative or clamped-clock boundary is omitted.

### F12: Task30 bound applied to SAME row

The complete eight-caller actual196_one_six_thirteen_fourth_ge_seven interface requires only actual canonical history, W>=5 和 first three coefficients1,6,13. The source applies it to the retained r at the exact third clock, whose fourth is3, obtaining7<=3.

### F13: Whole Task39 payload inverse

Removing only the ten-byte conclusion insertion ` ∧ a = 0` recovers the entire3319-byte parent type. Every original caller, witness, canonical clock, width, all-column join, carry vector 和 branch field is literal.

### F14: Selector on the original oldest witness

The selector obtains the full Task39 tuple once 和 returns it unchanged before proving the added field. Under a!=0, the retained a<=1 yields a1. The SAME s at the fourth clock has prefix[10,13,7,9], 和 originalW>=9 gives its widthW-1>=5, so the new obstruction applies directly.

### F15: Selected terminal coefficients

The full conclusion retains a 和 its original parent payload while adding a0. Thus the existing terminal source specializes to[10,4,7,9], low[0,1,0,0,0], high[1,0,0,1,1]. No replacement witness or extra caller is introduced.

### F16: Exact mathematical 和 execution scope

The first endpoint excludes actual[10,13,7,9] only under W>=5; the second strengthens the stated Task39 frontier. This does not establish occurrence, close Task40's other branches, prove a global descent/cycle invariant or resolve P196. Author91, finite4/304 and12 profile checks remain separate; actual Lean/native verification remains pending.
