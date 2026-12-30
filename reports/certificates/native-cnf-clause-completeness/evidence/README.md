# Original native CNF clause completeness

Status: canonical compilation, complete source-bound kernel checks, and all26 owned endpoint axiom audits passed. The receipt records the exact fresh or accepted-unchanged replay partition. P196 remains unresolved.

Every original Closed/Safe DFA, together with separately proved finite sample and prefix facts, supplies a satisfying assignment for all checked original native clause shapes. Concrete numeric CNF transfer requires exact relabel equality with the entire checked clause list. No saved solver verdict, selected22 core classification, new invariant, or P196 resolution is asserted here.

The seven typed variable families are transition d, terminal e, sample state s, acceptance, canonical safety reachability, native Rc and native X. State indices carry their exact finite bounds. Native end slots retain none versus some zero and represent ordinary center digit v by the canonical coefficient2v.

Twenty clause descriptors preserve each original literal order, one-hot totality and uniqueness, deterministic prefix propagation, both acceptance implications, sample facts, monitor rows and native input/edge/short/long terminal rows. The semantic assignment uses the original total DFA, the proved monitor reachability witness, and the proved45-state native closure witness.

The final numeric transfer theorem assumes exact equality of every relabelled clause, plus executable checks of all rule conditions. Arithmetic acceptance/rejection, physical implication and anchor/exclusion facts are explicit separate premises. No solver or trajectory process is invoked.

## Exact registered scope and remaining instance obligations

The [registry](../../../../lean/registry.d/NativeCNFClauseCompleteness.json) owns 26 endpoints in `Agent104.DFASafety.NativeCNF`. [ClauseSemantics.lean](../../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClauseSemantics.lean) owns 22 clause-satisfaction endpoints; [ClauseRules.lean](../../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClauseRules.lean) owns `checked_rule_holds`, `checked_rules_sat`, `closed_safe_checked_rules_sat` and `numeric_cnf_sat_of_checked_rules`.

The seven atom constructors distinguish transition, final-slot, prefix-state, sample-acceptance, monitor, native `Rc` and native `X` variables. State indices use `Fin N`; transition letters use `Fin 19`; native states use `Fin 45`; center slots use `Fin 11`. Sample/prefix lists themselves remain `List Nat`, and their asserted acceptance or label facts require the stated proofs. Slot 0 is no center; slot 1 is center coefficient 0, so absence and zero are distinct. The original DFA start is definitionally state 0.

Twenty rule constructors preserve literal signs and order, deterministic one-hot/run equations, both sample-acceptance directions, monitor rows and native closure rows. `Rule.check` tests the required distinctness, fact memberships, initial zero labels, permitted monitor inputs/terminals and exact native step/finish rows. `FactsSound M f` separately requires proofs of **every** listed positive, negative, implication, required-prefix-label and forbidden-prefix-label assertion; successful membership tests do not prove those facts.

For arbitrary original `DFA N`, `closed_safe_checked_rules_sat` assumes original `Closed M`, `Safe M`, `FactsSound M f` and successful checks for every selected rule. It reuses the [native closure witness](../../native-closure-row-completeness/evidence/README.md) and [canonical safety witness](../../folded-safety-completeness/evidence/README.md), then gives a Boolean assignment by classical decidability of their semantic predicates. No fixed state count, accepted actual196 seed or finite sample selection is implicit in this generic theorem.

The numeric transfer additionally assumes

```lean
cnf.relabel label = rs.map Rule.clause
```

for `label : Nat → Atom N`. This is equality of the entire ordered clause list, including every literal and its polarity. A hash, family count, inclusion or partial projection does not meet this premise. No injectivity premise on `label` is needed for this forward satisfaction implication. No concrete numeric map, complete selected native instance, proof of all its finite facts, checked rule extraction or solver refutation is supplied here; no selected22 core classification, actual invariant, unconditional new state bound or P196 verdict follows.

[The original receipt](verification.json) and [publication summary](canonical_publication_summary.json) record two selected modules, one group, 26 endpoint audits and two fresh official replays at source `ce36d081720e92d389cb1f49121bef011ff8c33f`, changed against `8de09b79c55f3ea0921f434b46855cb6280c5e1d` in run `51596903195`. The preparation-time `UNCOMPILED` and compilation-pending fields in [source_manifest.json](source_manifest.json), [publication_manifest.json](publication_manifest.json) and [independent_source_review.json](independent_source_review.json) remain historical records. Current whole-tree coverage is recorded separately in [VERIFICATION](../../../../docs/VERIFICATION.md#current-active-verification).
