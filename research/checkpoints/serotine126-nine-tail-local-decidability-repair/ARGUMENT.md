# Local certificate decidability and eliminator repair

Status: SOURCE_ONLY_NATIVE_PENDING. Exact repaired source/audit pair: 3069e3c2d98efa99abe6edf7868f98df4fb9d933.

## Actual observed failure

Root reported original run51861725848/job160338031812: the preceding one-column module completed all three native stages and is excluded from this repair and any retry. LocalClosure then failed its first compilation after1.027 seconds. The private RowLaws/EdgeLaws/GrowingPortLaws certificates did not synthesize their Decidable instances; the three Fin.cases assemblies reported that an expected type was unavailable; the final SelectedLocalProfile decision had the same instance problem.

The original log was collected solely by root. This author did not request any original log or artifact. The immutable parent record locator remains separately pending until root supplies it.

## Exact implementation change

Each of the sixteen row certificates, fifteen edge certificates and fifteen growing-port certificates now unfolds its own finite predicate immediately before the unchanged decide tactic. This exposes the bounded Fin quantifiers, natural-number comparisons/equalities and logical connectives to the existing Std decision instances. The final SelectedLocalProfile branch similarly unfolds that predicate before deciding it.

Each of the three existing Fin.cases chains now supplies the outer motive explicitly: the exact RowLaws family over Fin16, EdgeLaws family over Fin15, or GrowingPortLaws family over Fin15. Their original certificates, successor ordering, Fin0 terminal and final application to k remain unchanged. The official Lean4.19 Fin.cases declaration names this binder motive. The official application elaborator checks for a supplied named motive and then uses ordinary application elaboration instead of the expected-type-dependent eliminator path.

No reducibility attribute, new instance, convenience axiom or additional theorem was introduced. The complete delta consists of fifty unique sequential proof-local replacements, and reversing them recovers the exact original11946-byte source.

## Preserved contract and mathematical scope

Both complete public types and the921-byte imported audit remain identical. The first public growing_three_port_lower_bound proof, its private arithmetic lemma, all four predicates, all three coefficient/cut tables, all three table accessors, imports, resource controls and axiom commands are unchanged.

The existential local_nine_tail_nonclosure still establishes only the explicitly stated finite local equations. It does not assert complete-word symmetry, actual carry functions, an actual196 orbit or realization of this collar. Root's separately communicated width21 physical histories are retained as a real obstruction to a forward-only all-width exclusion; this repair neither evaluates those witnesses nor imports them as assumptions.

## Validation

The complete forward and inverse substitutions are exact. 173 executed static checks cover every changed private type, each predicate unfold, all three motives, both expanded audit types, the untouched literal declarations and all resource options. Official Lean4.19 source identities and the relevant binder/dispatch evidence are recorded separately.

No Lean/native command, accepted-proof replay, original-log fetch, artifact download, intake validator or root-owned reference mutation was performed. Repaired elaboration and actual native acceptance are unverified until root's isolated LocalClosure run.
