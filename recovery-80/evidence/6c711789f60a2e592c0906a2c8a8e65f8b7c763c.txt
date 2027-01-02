# Original physical odd-matched to even-or-nine flat-color switch obstruction

The exact Lean module OddMatchedSwitch.lean imports the repository's unchanged LychrelDigitSums foundations.

For an admissible physical source with a true no-overflow step F, assume:

* every ordinary source folded sum is odd and its two outgoing physical carry bits agree;
* every odd ordinary emitted folded sum equals nine.

Then every source folded sum (including the actual center when odd) is at most nine. Hence the source is a BadWord and the actual original decimal reverse-and-add step is a literal palindrome. This is a one-transition theorem for arbitrary actual widths, not a hypothetical modified carry machine.

The local implication is elementary: if the two inward bits l,h differ, their sum is 1. The emitted label is odd, hence 9. Since outgoing carries agree, 2q+1-20c=9, forcing q=4 or14, contrary to odd q. Thus inward bits agree. The matched outgoing and newly forced matched inward equalities propagate both directional carries as zero from the actual head throughout the folded prefix; the actual central carry equation handles the odd case. Every source pair sum is low, and the original numeric palindrome criterion applies.

This rules out a safe F color switch in one proposed parity architecture, not all phase-color invariants, not nonzero mod9 classes generally, and not decimal Lychrel existence. The exact immutable Lean blob 86b04e23dae1554896e6976a464c2fb0ccae8cac passed Lean 4.19 warnings-as-errors and independent official lean4checker. The first three theorem endpoints have axioms propext and Quot.sound only; the numeric corollary has propext, Classical.choice, Quot.sound. No sorry/admit/native_decide or external proof oracle.
