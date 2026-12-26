# Complete arbitrary-period carry correspondence

**LEAN-VERIFIED.** This package completes `REPORT_204`, Theorem 1, and `REPORT_214`, Section 2. The earlier packages cover the fixed-point, period-two and saturated period-three/four classifications; this package closes the general carry-existence, uniqueness and finite-word correspondence used before those classifications.

There are five modules and 30 registered endpoints. All periods are arbitrary positive natural numbers, with no upper bound or finite table of permitted periods.

## Literal periodic rows and reset windows

For a period p and source coefficients w(0),...,w(p-1), `row p w i` reads the coefficient at the nonnegative residue of the integer index i modulo p. This retains the absolute spatial phase, including negative indices. The data hypotheses are exactly that each displayed coefficient is between zero and 18 and at least one differs from nine.

`row_periodic` proves the literal period. `row_resets` proves that every interval [a,a+p) contains a nonnine coefficient: if j is a fixed nonnine source position, choose the offset (j-a) modulo p. The proof establishes both interval bounds and equality to the original source coefficient. This supplies the complete arbitrary-period reset argument rather than assuming a reset near each queried coordinate.

`Windows.lean` connects the existing finite list-normalizer scanner to `IncomingCarry.carryIn`, then reuses its exact concatenation and nonnine synchronization theorems. All scanners are actual decimal normalization with an entering bit; no separate carry automaton or trusted finite computation is introduced.

## Constructed and unique directional carries

Define the incoming ascending carry at i by scanning exactly the previous p coefficients with entering zero. Define the descending carry by reflecting the row, applying the same scanner, and reflecting the result. These are explicit functions, not chosen witnesses.

The reset theorem makes the final carry of each p-cell scan independent of its entering bit. Splitting a p+1-cell scan at either end proves the exact forward recurrence. Reflection proves the reverse recurrence. Thus `left_spec` and `right_spec` establish binary carries satisfying

\[
 a_{i+1}=\lfloor(q_i+a_i)/10\rfloor,
 \qquad d_{i-1}=\lfloor(q_i+d_i)/10\rfloor.
\]

`left_unique` and `right_unique` prove uniqueness even among competing fields that are not assumed periodic. Any competing field agrees with an actual scan over the preceding or following p positions; the reset in that window eliminates its entering value. Translation by p proves that the constructed fields have period p. `cyclic_fields` collects existence, uniqueness and periodicity for every literal nonneutral source block.

`first_period_sync` states that scanning one full period from any coordinate with either entering bit gives the constructed outgoing carry. `period_normalization` proves that starting with the constructed cyclic carry returns the same carry after that full period. These establish both the finite synchronization claim and the cyclic starting-carry claim in the papers.

## Anchored bulk maps and actual finite words

Write

\[
 U_i=(q_i+a_i)\bmod10,
 \qquad V_i=(q_i+d_i)\bmod10.
\]

The formal bulk map is exactly \(F_0(q)_i=U_i+V_i\) without overflow and \(F_1(q)_i=U_i+V_{i-1}\) with overflow. Its output remains in 0,...,18 and has period p. The descending field d_i is the incoming carry at source column i. In REPORT_214's shifted notation, B_i=d_(i-1); this explains the apparent index difference between the two reports.

The expanded identities are proved as signed integer equalities:

\[
 F_0(q)_i=2q_i+a_i+d_i-10(a_{i+1}+d_{i-1}),
\]

\[
 F_1(q)_i=q_i+q_{i-1}+a_i+d_{i-1}
             -10(a_{i+1}+d_{i-2}).
\]

If every coefficient is nonnine, the existing reset rule identifies a_i with the high/low bit of q_(i-1) and d_i with the bit of q_(i+1). `nonneutral_zero` and `nonneutral_one` derive the exact two formulas in REPORT_214 equation 2.5, including its f(q)=q-9s notation.

`local_left` and `local_right` compare these constructed carries with arbitrary actual carry fields whenever the relevant p-cell windows agree. Consequently, if a finite profile agrees with the periodic row on [lo,hi), its actual updated coefficient at every i with lo+p<=i and i+p<hi is the stated bulk value. Only the initial coefficient agreement is assumed.

`finite_periodic_step` connects this statement to the existing complete normalize-and-refold operation on bounded symmetric words. `ordinary_periodic_step` specializes it to the actual pair word of an ordinary integer. Its overflow flag is the original whole-word normalizer's computed terminal carry. There is no independent clock choice, future matching condition, selected cyclic-carry premise, or asserted persistence into later steps.

`finite_overflow_edges` separately proves the exact two finite endpoints: whenever the actual terminal carry is one, both new outer coefficients equal 1+(q_0 mod10). The proof uses the full finite-profile bridge, the actual carry at the final column, the exact new length, and reflection symmetry. It does not extrapolate an interior formula across the appended overflow digit.

## Complete all-nine exception

The nonneutral uniqueness theorem deliberately requires a reset. For the all-nine row, `neutral_carries_iff` proves that every valid pair of directional fields is exactly a pair of independent constant bits A,B. Conversely, each such pair satisfies the actual recurrences. The four possibilities are therefore complete.

`neutral_band_step` reuses the already verified neutral-interval carry lemmas to derive the actual finite interior output

\[
 18-9(A+B),
\]

where A and B are the actual entry carries of that band. The four values are 18,9,9,0. `ordinary_neutral_step` supplies the ordinary-integer version with its computed overflow flag. In particular, no single boundary-independent map is silently assigned to an undecorated all-nine band.

## Verification and scope

All five modules compile under the repository's Lean 4.19.0 environment, and all 30 endpoint axiom prints use only the permitted standard axioms. An independent read-only semantic review passed against both source sections, including descending-carry indexing, actual overflow, neutral exceptions and the absence of future matching. Publication is gated by the repository's official isolated `python3 tools/verify.py --changed` run, with kernel replay and endpoint axiom audit.

This package proves the complete one-step periodic carry correspondence and all exceptional carry cases. It does not assert that an interior survives indefinitely, construct returning finite interfaces, provide a growing finite template, or prove decimal Lychrel existence. Those conclusions require additional arguments beyond the source theorem converted here.
