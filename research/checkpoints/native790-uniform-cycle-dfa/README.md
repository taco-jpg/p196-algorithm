# Native790 UniformCycleDFA (checked)

Lean4.19.0 strict -j1 source compilation and official same-object lean4checker replay both exit0. 48 printed theorem axiom endpoints, only propext, Classical.choice, Quot.sound or none. Imports #625 checked LiteralNormalizedCycle a4785233d56a78e4eac60a180c12561a94893afb and earlier BasinSeparator 45f1113ebf41f533e239884dc0916300ce5896e3.

Fully executable actual original DFA construction from a passing normalized uniform cycle with genuine seed trace entry and safe finite prefix. Each phase j (<T) threshold B_j=2(T-j)+1+gainStock C j; all exponents m≥B_j exactly union of first-block images of all starts n≥2T+1. Transition m→m−2+normGain; threshold transport; exact return and nonnegative cumulative gain preserve phase0 threshold. This is a regular forward invariant (possibly proper superset of the particular actual infinite orbit), not an assertion every accepted word occurs. Every accepted word physical and no immediate original BadWord, including both original patterns; hence Closed+Safe. Finite prefix singletons use actual orbit trace. Entry checker confirms actual original folded equality, threshold and no bad prefix. Checked cycle+entry produces named original cycleDFA, seed acceptance, exact original Checker, and consequently Lychrel196.IsLychrel 196. No concrete cycle or entry asserted, no actual Lychrel conclusion.

Regular compiler independently uses literal singleton and p x* s finite derivative languages, exact center checks, finite suffix pool, explicit executable bitmask subset DFA (state zero reserved). Handles overlapping suffix/core labels without nondeterministic ambiguity. Exact state count 2^(sum pattern weights)+1, weights exact literal |p|+1 and star |mandatory prefix|+|suffix|+2. No noncomputable state representative. Includes small finite overlap/terminal control, not a cycle witness.

Source sha256 0aa18cdfe2945ad9dc62eae0a55f104aa51dc4c31649ecf404c0183762d6a0a4; object 63b796612a82614491fcbf601bb1bb5f40657375c317048e49873e1afe5269f9; gzip 6bf27555362bb553332ee808619ccc652c9228391ca090d87a573d5760d4d46f. Same-object checker, not independent replay of all dependencies.

Axioms:
```
'Native790.UniformCycleDFA.terminal_exact' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.literal_delta_exact' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.delta_exact' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.self_mem_tails' depends on axioms: [propext]
'Native790.UniformCycleDFA.self_mem_patternPool' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.literal_delta_pool' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.delta_pool' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.start_in_pool' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.tails_closed' depends on axioms: [propext]
'Native790.UniformCycleDFA.patternPool_closed' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.consume_closed' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.consume_language' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.select_bits' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.decode_encode' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.decode_encode_mem' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.decode_start' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.select_sound' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.decode_pooled' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.transition_language' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.run_language' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.machine_exact' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.threshold_zero' does not depend on any axioms
'Native790.UniformCycleDFA.threshold_min' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.cycle_phase_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.UniformCycleDFA.threshold_next' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.cycle_language_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.UniformCycleDFA.cycle_language_physical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.UniformCycleDFA.cycle_language_nonbad' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.phasePattern_exact' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.invariant_exact' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.cycleDFA_exact' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.invariant_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.UniformCycleDFA.invariant_physical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.UniformCycleDFA.invariant_nonbad' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.invariant_seed' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.badword_finite' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.cycleDFA_checker' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.UniformCycleDFA.cycleDFA_legal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.UniformCycleDFA.checkEntry_iff' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.checked_cycle_DFA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.UniformCycleDFA.checked_cycle_exists_DFA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.UniformCycleDFA.checked_cycle_lychrel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.UniformCycleDFA.phase_union_exact_images' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.UniformCycleDFA.tails_length' depends on axioms: [propext]
'Native790.UniformCycleDFA.patternPool_length' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.pool_length' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.state_count' depends on axioms: [propext, Quot.sound]
'Native790.UniformCycleDFA.test_pattern_machine' depends on axioms: [propext, Quot.sound]
```
