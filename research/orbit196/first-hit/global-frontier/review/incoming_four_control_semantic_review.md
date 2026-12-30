# IncomingFourControl static semantic and API review

Status: PASS for the inspected draft source. This review does not execute its finite decide obligations or claim compilation, kernel replay, or imported axiom verification. Those gates belong to the module owner.

The nine public endpoints use the existing original reverse-and-add definitions. Trace, canonical, width, and residue claims have finite scope `k <= 5`; final-carry claims have scope `k < 5`. Both first-hit statements include nonpalindromicity of the starting state. The explicit wide source is `100529 * (1 + 10^7 + 10^14 + 10^21 + 10^28)`. No general block-repetition result is assumed.

`canonical_concrete` matches the foundation definition: positive width, each digit at most nine, positive lead, and exact represented value. The digit bound follows from `Nat.mod_lt` and `Nat.le_of_lt_succ` after unfolding `decimalDigit`. Rewriting the wide trace and splitting its six source indices leaves concrete decidable obligations. No apparent tactic-shape mismatch was found; actual elaboration and resource use remain to be checked by the owner.

The wide widths are 34 at local source0 and 35 at sources1 through5. The claimed carry sequence is 1 at source0 and 0 at sources1 through4; the endpoint does not claim a carry at source5. This places the first palindrome after one growth addition and four nongrowth additions.

The small residue control uses actual196 times `5+k`; the wide control uses `112+k`. The two coarse width inequalities are only numerical inequalities at those placed clocks. Matching residues modulo99,11,9 and satisfying these width bounds do not establish actual196 orbit membership, exact actual196 width, or impossibility of the four-addition branch. The control's role is to test the strength of proposed necessary conditions after its proof gates pass.

The companion JSON records exact source hashes, all nine endpoint names, and review limits.
