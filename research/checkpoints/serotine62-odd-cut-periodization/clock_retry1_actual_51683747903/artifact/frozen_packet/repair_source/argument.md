# StationaryClockComplement proof-only repair

## Status 和 preserved failure

UNCOMPILED repair candidate for the same four public endpoints. Exact failed source c88d13a01c82bd97306c62f0dbca88f3756b69850b417440cb3a37f3982cf2eb is preserved separately as StationaryClockComplement.original_c88.lean, copied from the original failed-run artifact.

Root's actual receipt reports first Complement compilation ending with exit-9,1199.7395 user CPU seconds,0.217 system CPU seconds,1200.222 elapsed seconds,wall_timeout=false,no cleanup error,no emitted object, 和 an empty Lean log. This is consistent with a CPU-limit termination. The log does not identify a stalled declaration. No exact declaration or cause is claimed to have been observed.

The candidate addresses a visible static proof-search risk: the original repeated Omega calls occur after destructuring full nested TwoTailStep/ThreeTailStep relations. Their contexts contain many nested divisions, remainders, conditionals, equalities, 和 bounds that are unnecessary for each local arithmetic obligation.

## Repair mechanism

1. A private carry_bound lemma proves (q+i)/10≤1 using only q≤18 和 i≤1. Every nested carry bound now applies this fixed lemma to its immediate bounded source pair. Omega does not receive the entire tail relation.
2. A private top_quotient_complement lemma proves (18-u)/10=1-u/10 using only u≤18 和 u≠9. The original exclusion of9 is retained exactly.
3. A private complement_mod_sum lemma proves18-(p%10+q%10)=(9-p%10)+(9-q%10), using only the two Nat.mod_lt facts in a two-variable context.
4. After the existing Boolean cases, each complemented boundary/update equality is obtained by congrArg (fun n : Nat =>18-n) applied to the ORIGINAL equality, then simplified with complement_mod_sum. No Omega call remains in either relation proof.
5. Complemented coefficient/inlet bounds use Nat.sub_le directly.
6. Clock parity is isolated in private even_clock_offset(rotation), then parity_after_offset uses Nat.add_mod. normalized_three_tail reuses this arithmetic result without calling Omega in the context of its full ThreeTailStep premise.

Exactly four Omega sites remain: carry_bound,top_quotient_complement,complement_mod_sum, 和 even_clock_offset. Each is proved in its own small parameter context before any tail relation is introduced.

## Mathematical preservation

The accepted Words.complement_column-based carry_complement 和 digit_complement proofs remain byte-for-byte unchanged. They still transform the same source coefficient/inlet pairs.

The two-tail 和 three-tail transport retains both original Boolean flags. Taking congrArg under natural subtraction is legitimate without an extra target bound; complement_mod_sum uses the two digit remainder bounds to rewrite the result exactly. In the boundary's m=false case it also rewrites the left sum of the two original bulk digits. No source, target, or quotient is replaced.

The same u≠9 guard remains on three_tail_complement. Arbitrary six-clock rotation, the same complement choice, the original target-validity premise, 和 the visible source quotient are preserved.

## Exact static comparison

Pure-data comparison of the original artifact source 和 candidate confirms:

- all four public theorem statements are byte-identical;
- all six public definitions are byte-identical;
- imports 和 all resource/heartbeat options are unchanged;
- the accepted Words adapter proofs are unchanged;
- both closed six-clock certificates are unchanged;
- public endpoint names/order remain exactly the original four;
- no proof placeholder, custom axiom, native_decide, or custom metaprogramming was added.

The existing full imported-type audit therefore retains the same intended statements. This comparison does not replace actual elaboration or imported-object checking.

## Scope 和 evidence

The unified diff records the complete proof-only change. The original c88 source remains intact in the failed artifact 和 its separate work copy. The repair is saved only at work/StationaryClockComplement.repair.lean; the active source, controller, pins, runtime limits, workflows, 和 refs were not modified.

No native compiler/checker process, diagnostic replay, accepted-dependency proof rerun, or runtime retrieval occurred while preparing this candidate. Its runtime behavior is unmeasured. Compilation, official same-object replay, 和 imported type/axiom evidence remain pending the parent's coordinated retry.
