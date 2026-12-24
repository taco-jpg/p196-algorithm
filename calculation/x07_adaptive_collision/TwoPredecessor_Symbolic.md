# Regular-target backward structure

## Scope and current verification boundary

The ordinary map is `Lychrel196.step`; the regular integer is

\[
N_s=11\cdot10^s(10^{s+2}-1),\qquad s\ge2.
\]

The two new symbolic modules are source-complete research drafts awaiting
compilation and official replay. They contain no proof placeholders.
`BackwardZeroWitness.lean` passed local compilation, official kernel replay,
and all15 endpoint axiom audits, with unchanged dependency hashes. Receipt:
`verification/P196_X07AdaptiveZeros_BackwardZeroWitness/attempt_0002/receipt.json`
(SHA256 `27c118a45f4c0e721eaa9cb4eb89bc151057ebbe2d5d867c737bf346fe4d4241`).
Its exact source SHA256 is
`aa0dc1c3c06875ba17420b9d596d12616e2f67b3f65f9d18c1f2a1c76945594a`.
The full project gate is not claimed passed.

The symbolic statements apply to actual canonical decimal digits and their
paired-column function. No free carry ports replace the computed complete
carry stream. None of these statements establishes membership in the orbit
of 196, unrestricted regular-family nonreturn, or the P196 conjecture.

## Reused results and avoided duplication

`X07AdaptiveZeros.regular_predecessor_model_shape` already identifies
the entire paired word immediately before a regular target:

\[
[10,9]\,9^{s-2}[8,18,8]9^{s-2}[9,10].
\]

That theorem is in `RegularPredecessorShape.lean`. Its value and normalization are inherited
from `PaperX07ShortReturns.Rows`, rather than reproved here.

The generic nongrowth neutral inverse already exists in
`N152CarrySeparation.NeutralRunInverse`. In particular, `neutral_cell`,
`Route`, `neutral_ports_iff`, `route_strip`, `route_phase`, and `route_mass`
provide the four-state language and its exact normalization semantics.
The cycle `[14,14,4,4]` is the existing `cycle01` theorem. No second neutral
transducer or finite transition enumeration was introduced.

The overflow prefix induction is extracted, without mathematical changes,
from the prior `TwoPredecessorOverflow` proof as
`regular_prefix_overflow_chain`. Its public API is shared with the positivity
consumer; the new shape proof does not copy that induction.

## Overflow two-step branch

Let `q` be the actual paired word two additions before `N_s`, and suppose
its first step overflows. Then its width is `2*s+2`.

The shared chain fixes, for every `i<s`,

\[
q_i=9,\qquad c_{i+1}=0,\qquad c_{L-i}=1.
\]

At the central boundary the output coefficient eight gives
`q_s=8+10*c_(s+1)`. Reflection identifies `q_(s+1)=q_s`. The actual carry
at `s+2`, already fixed to one by the chain, excludes the eight alternative.
Thus both central coefficients are eighteen. The complete source word is

\[
9^s[18,18]9^s.
\]

Draft source: `drafts/X07AdaptiveZeros/TwoPredecessorShape.lean`.
Public endpoints are `regular_prefix_overflow_centre`,
`source_regular_prefix_overflow_shape`, and
`regular_two_predecessor_model_shape_overflow`, all under
`X07AdaptiveZeros`. The last endpoint retains the true ordinary two-step
landing as its premise and returns the exact source width and every
in-range coefficient.

## Nongrowth two-step branch

Here the actual source width is `2*s+3`. The existing two-column inverse
fixes the outer coefficients to `[5,4]` and the actual inner carry pair to
`(c_2,c_(L-2))=(0,1)`.

Let `U` be the actual source coefficients at indices `2,...,s-1`, in that
order. Its length is `s-2`. The new physical interval adapter applies the
existing neutral grammar to those precise cells. In the established coding,
states `0,1,2,3` mean carry pairs `00,01,11,10`. Its six transitions are:

| Old carry pair | Source coefficient | New carry pair |
|---|---:|---|
| 01 | 9 | 01 |
| 01 | 14 | 11 |
| 11 | 14 | 10 |
| 10 | 9 | 10 |
| 10 | 4 | 00 |
| 00 | 4 | 01 |

The target's central eight and eighteen, together with actual source-center
parity, leave precisely these necessary alternatives:

\[
\begin{aligned}
&\operatorname{Route}(1,U,1),
&&[5,4]U[14,8,14]\operatorname{rev}(U)[4,5],\\
&\operatorname{Route}(1,U,2),
&&[5,4]U[13,18,13]\operatorname{rev}(U)[4,5].
\end{aligned}
\]

Draft source: `drafts/X07AdaptiveZeros/TwoPredecessorLanguage.lean`.
The main endpoint is
`X07AdaptiveZeros.RegularInverseLanguage.regular_two_predecessor_model_language_no_overflow`.
It proves necessity from a true ordinary landing. A converse realization
theorem for the complete surrounding word is not asserted by this draft.

## Failed backward-positivity invariant

The two-step positivity result cannot be extended to arbitrary ancestors,
even after requiring a large target, nonpalindromic antecedents, and
divisibility by 99 throughout the antecedent segment.

The saved literal construction for `s=27` has canonical source width55,
an actual zero paired coefficient at index1, and three nonpalindromic
antecedents, each a multiple of99, before landing exactly at `N_27`.
Its paired source is the alternating `[18,0]` construction with the selected
odd coefficient pairs changed to nine. All ordinary integer values, decimal
digits, and paired coefficients are stored in
`third_ancestor_nonpal_witnesses.json`, variant `target27_divisible99`.

`backward_zero_witness.py` checks those exact records and emits the Lean
module `P196.X07AdaptiveZeros.BackwardZeroWitness`. Besides the canonical,
paired-row, and step-chain certificates, its decisive endpoint is
`not_nonpal_multiple99_backward_positive`. This refutes that proposed
invariant, not P196. Its source and all15 endpoint names are pinned in
`backward_zero_witness.json`.

The earlier, weaker source was preserved byte-exact in
`checkpoints/backward_zero_witness_0a06/` before strengthening it. Its first
local verification attempt was interrupted intentionally, without a pass
claim. The symbolic Shape and Language drafts remain separate from these
finite ordinary counterexamples.
