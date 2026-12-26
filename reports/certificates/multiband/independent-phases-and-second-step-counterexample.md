# REPORT_208 section7: independent phases and the complete second-step counterexample

## Source and scope

This package converts the mathematical claims in section7 of `reports/certificates/return-guards/satisfiability-and-thresholds-paper.md`. It specializes the already verified arbitrary-band normalization to the source's two independent legal phases, constructs the exact finite cyclic checker, proves its conditional ordinary soundness, and proves every member of the displayed counterexample family reaches a palindrome on its second addition.

It imports `PaperMultiBand` and `PaperMultiBandSafety` instead of reimplementing their carry calculation. The original `Agent109.norm`, `normalize`, `pairWord`, and the original `Lychrel196.step` and `Palindrome` are used throughout. There is no replacement numeric recurrence or assumed future ordinary correspondence.

The 1000-step numerical experiment and final415-digit count in the paper are separate computational controls. This package verifies the displayed seed and its first two numerical additions, but does not claim that larger experiment.

## Independent state and exact local transition

`State` contains two phases `a,b` and the three finite words `B,A,C`. Its literal word is

`B a^G A b^H C b^H reverse(A) a^G reverse(B)`.

Validity requires the original legal-phase condition separately for `a` and `b`, and coefficients at most18 in all three finite words. Neither complementarity nor symmetry of the supplied center is a local hypothesis.

`State.config` embeds this exact word into the verified two-layer multiband representation, using physical band lengths `G,H`. The subtraction of2 is used only with explicit `G,H>=2` in all word and transition statements. `State.actual_clock` derives the clock from the actual complete-word normalization; it is the finite exterior clock, not freely chosen input data.

`State.raw_step` proves the literal successor identity with phases `2*tOf(a),2*tOf(b)`, the exact three raw finite blocks, and remaining lengths `G+gamma-2,H+gamma-2`. Both overflow alignments are covered by the imported actual normalization theorem. `State.next_phases` proves both new phases remain legal. `State.ordinary_raw_step` transfers the exact identity to the original ordinary integer step from a literal source `pairWord` equality.

`State.StepPal` is exactly the conjunction of the exterior-arm equality, interface-arm equality, and central normalized-word symmetry. Reversing the right arms matches the paper's mirrored-arm convention. `State.normalized_palindrome` proves both directions of the finite test for every legal state and every `G,H>=2`; `State.ordinary_palindrome` identifies it with the palindrome predicate on the actual successor integer.

## Literal trims and the finite cyclic checker

`Trim` records the exterior strip, the two independently chosen interface strips, and the equal center strips. `Link` contains both phase updates and all three literal raw-block equalities. No maximal-strip condition is imposed.

`Link.config_step` constructs the original multiband `CoreTrim` and `LegalStep`, including both exact run-length equations. `Link.ordinary_step` derives the actual successor representation. Its length updates are

`G' = G + gamma + j + left - 2`,

`H' = H + gamma + right + center - 2`.

Every subtraction is guarded by source and target physical lengths at least2. `LocalOK` requires source validity, the literal link, failure of the exact palindrome test, both lower bounds at least2, and the paper's original two lower-bound inequalities. Those inequalities are written without truncated subtraction, as `nextLower+2 <= currentLower+gamma+strips`. `local_guard_propagation` proves they propagate every larger starting length.

`Certificate` is an actual finite list of rows. Each row contains its state, trim, and two lower bounds. The Boolean checker requires a nonempty list and checks every local condition, including the last-to-first link. `Certificate.check_iff` proves exact equivalence with all these finite conditions.

`Certificate.representations` starts from an explicit ordinary integer whose pair word is the first template with lengths above the first bounds. It constructs the exact representation of every later original ordinary iterate, with the phase index reduced modulo the actual list length and both lower bounds maintained. No future matching or symbolic infinite path is assumed.

`Certificate.sound` then proves that every ordinary iterate of `step(n)`, including time0, is nonpalindromic. The explicit initial realization remains a hypothesis. This proof does not infer the original complementary checker's automatic-admissibility theorem for independent phases, and it does not construct an accepted cyclic certificate.

## The complete displayed family

The source's initial state is exactly `(a,b,B,A,C)=(2,4,[10],[],[])`. The proof is quantified over arbitrary natural band lengths, with `G,H>=2` only where the transition theorem needs them.

`initial_shape` proves the word is symmetric and has even length `2*G+2*H+2`. `initial_realized` constructs a positive canonical ordinary realization for every pair of lengths, using the original mirrored-word realization theorem. Positivity and canonical digit conversion are proved, not assumed.

`initial_output_ends` identifies the normalized output's units digit0 and new leading digit1. `initial_ordinary_ends` transfers those statements to the canonical digits of the actual ordinary successor. `initial_first_not_palindrome` proves that successor is not a palindrome.

The finite raw calculation is checked by kernel reduction: the next state is exactly `(4,8,[1,3],[6],[8])`, and the actual first successor pair word uses band lengths `G-1,H-1`. These lengths can equal1; the second-step argument does not incorrectly reuse a theorem requiring lengths at least2.

`following_low` proves every coefficient in that successor word is at most8 for all lengths. A direct list induction proves normalization with incoming carry0 leaves any word of digits below10 unchanged. The successor word is symmetric, so `initial_second_palindrome` proves the second ordinary output is a palindrome for every actual realization of every original family member with `G,H>=2`.

`initial_not_complementary` proves strict separation from the original complementary template class. Every coefficient of the family belongs to `{2,4,10}`. A complementary template with both protected bands of length at least2 must contain both legal `c` and `18-c`, and no such pair is contained in that alphabet. The theorem quantifies over all possible replacement finite blocks and both replacement band lengths.

`displayed_numeric_control` checks the exact canonical source pair word of9224400001 and the additions

`9224400001 -> 10224444230 -> 13468886431`.

These are kernel-evaluated finite equalities. The all-length second-palindrome theorem is proved separately and does not extrapolate from them.

## Modules and verification

| Module | Responsibility |
|---|---|
| `Model` | Literal two-band adapter, actual clock, raw identity, phase closure and exact palindrome equivalence |
| `Local` | Every literal trim and both guarded length updates, ordinary step and lower-bound propagation |
| `Certificate` | Actual finite list checker, exact check equivalence, every ordinary representation and all-time conditional safety |
| `Family` | Positive realizations, shape, actual output ends, strict separation, entire second-step counterexample and finite numeric control |

The root is `P196.Bands.MultiBand.IndependentPhases.Family`. Four modules contain23 registered endpoints. They compile in Lean4.19.0 using only the standard library and the existing repository. All printed theorem axiom reports contain only the permitted `propext`, `Classical.choice`, and `Quot.sound`; the finite numerical control has no axioms. The repository gate and independent lean4checker replay are required before publication.

The package proves a conditional checker extension and a complete counterexample family. It supplies no accepted independent-phase cycle or decimal Lychrel witness.
