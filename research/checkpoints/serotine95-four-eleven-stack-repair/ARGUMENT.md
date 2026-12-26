# FourEleven bounded private proof repair

**Status: SOURCE_ONLY_REPAIR_CANDIDATE_GENUINE_REVIEW_AND_NATIVE_PENDING.**

The paired source/full1 audit is `d5f1bf2844ced004da404bc7a7055344424b0024`. Every public/private statement, the complete public proof, all17 unaffected declarations, options 和 audit bytes remain exact to the previously reviewed eed931 source. The complete before/after inverse is in SOURCE_DELTA.json.

## Observed failure

The saved original run51954599905/job160633996337 at0898825 failed its first FourEleven compilation. The emitted stage reports returncode-6 after4.531844325 seconds, no timeout, no warning 和 no object. The diagnostic is “Stack overflow detected. Aborting.” It gives no source location. Root's saved transcript parser reports86 checks with zero failures; its conclusion is zero accepted modules, with the other three modules unattempted.

This checkpoint reads only the already-saved diagnostic excerpt 和 root receipt at09db0695. The original terminal remains Root CLOSED1. The failure is not attributed to a particular tactic without a later native measurement.

## Exact candidate change

Only three private bit-case proof endings change:

| Private lemma | Existing case variables | New explicit leaves |
|---|---|---|
| growing_four_zero_third | z,f,g,c | c=1; x=1+9f; (x+z)/10=f |
| growing_four_zero_fourth | f,g,h,e | x=2e+9g; (x+f)/10=g; g<=e+f; the original implication |
| growing_four_one_fourth | f,g,h,c,e | c=1; e=1; f=1; g=0; h=0; x=9; (x+f)/10=1 |

Each existing bit disjunction is retained. After those substitutions the expressions are scalar arithmetic with the same bounded x, backward quotient 和 emitted residue premises. An initial omega attempt can close contradictory cases. Otherwise the proof explicitly constructs the original3-,4- or7-component conjunction; each arithmetic component has its own omega proof.

The fourth component of growing_four_zero_fourth retains the exact implication `e=0 -> g=1 -> h=1`. Its two premises are introduced before the arithmetic proof. No implication or wrap case is dropped.

The three broad context/goal simplification endings are removed. No new axiom, theorem statement, helper import, arithmetic census, tactic extension, resource setting or suppression is introduced. Source size decreases by159 bytes.

## Scope preserved

The original SAME canonical predecessor cover remains unchanged, including both clocks, full width/column joins, the corrected independent z/f/g/h bits in the b=0 branch, g<=e+f, its final-cut implication, 和 the b=1 exact [13,18,13,9] branch. The previously rejected extra f<=z inequality stays absent.

This is a repair candidate, not a claimed successful compilation or measured stack improvement. The genuine source review must inspect these actual three proof replacements. A later root-owned native run is still required for acceptance.

## Static checkpoint verification

The portable checker reproduces56 source/API/evidence checks. It checks all20 signatures, all17 unchanged complete declarations, both whole-source delta directions, the complete public/audit raw type, all16 caller arguments, source/audit pins 和 the exact saved failure identity. It does not execute Lean or the original scalar census.

The paired audit remains2,694 bytes, Git9eba66bc6d8a2c2af3051c9542373ecec884b7a8. The source/audit roles both bind the new immutable pair. The proposed next native order is Source35, TwoFourSeven, TenTwelve, repaired FourEleven last; that control successor is separate work, with no gate edit in this source checkpoint.
