# Complete A source reduction

Status: Lean source drafted; parent owns compilation and official replay.
New source: lean/P196/Direct196Overflow/ZeroGapAFull.lean
Blob: c88e4480eb5992fc564ba44613c350aa525a2ebe
Endpoints: source_classification; actual196_full_previous_values.

## Exact scope
Let the actual canonical coefficient word of orbit(196,t) have full width m+6 and fitting prefix A.target(m,0), with m>=1 and t>=102. The proof retains the actual canonical predecessor at t-1, then the actual predecessor at t-2. It does not assume that an arbitrary admissible word has a predecessor.

Existing ZeroGap196Strong gives the same-width preceding A.source(m,10). ZeroGapASecondActual then gives actual width m+5 at time t-2, actual final carry1, leading coefficient14, and membership in the existing rowsZero(m). It removes the alternative [2,15,2,0] only because that word has an actual further predecessor and its exact existing prefix inverse is empty.

## Full-word reduction
Actual reflection at width m+5 requires the final two row coefficients to equal the reversed first two. The supplied eleven rows therefore reduce to:
* [14,5] ++ 0^(m+1) ++ [5,14];
* [14,14] ++ 0^(m+1) ++ [14,14];
* [14,14] ++ 9^(m+1) ++ [14,14].

The last word is admissible only when m is odd: otherwise its odd-width centre is9, contradicting even centre parity.

The first word is excluded at actual t-2>=100 by the accepted Agent124.FwdW3 invariant. Its exact first-three lookup [14,5,0] is absent from the existing saved fset. This is a lookup of the accepted4194-state set, not a new closure.

## Ordinary values with exact time
The two surviving full words are evaluated using DecimalDigits.value and the existing step_eq_word_value bridge. Therefore orbit(196,t-1) is either154*(10^(m+3)+1), or155*10^(m+3)+54 with m odd. The theorem retains the canonical t-2 coefficient word and actual final carry in addition to this value.

This strengthens the prior complete-A value reduction orbit(196,t)=605*(10^(m+3)+1), followed by1111*(10^(m+3)+1). It does not exclude the two remaining preceding families and does not prove P196.

## Source dependencies and helper exports
* ZeroGapASecondActual:77f8ff5aeed46f6958e21075957ffc4fa403ebd2 (parent Gate10 intake).
* ZeroGapAValue: c80b24579a176ad0cea5a39417ffff8db61d9fc8, visibility-only export of prefix_wordValue plus its axiom print; earlier f22 endpoint bodies unchanged.
* ZeroGapBValue:75510d455b4b59890aff3ae74438df8ec1b2c607, visibility-only export of nine_prefix plus its axiom print relative to Gate10 public38ff version.
* Existing ForwardPrefix.late_prefix_mem and unchanged FwdW3 source tree.

No fixed-width search, trajectory scan, inverse closure, or new automaton census was performed for this result.
