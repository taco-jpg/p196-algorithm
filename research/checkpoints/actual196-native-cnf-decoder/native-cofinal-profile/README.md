# Native #629 exact cofinal profile refinement (generic)

Checked 12 declarations, Lean 4.19.0, strict warning-as-error compile, original official same-object replay for both modules, fresh imported axiom audit all exit 0. Only propext, Classical.choice, Quot.sound (or none). No sorry/admit/native_decide. Depends on exact parent ffb2225be3fb766fa940533a76039c5c7b8b1e65, original definitions unchanged. This is not an all-N obstruction for arbitrary DFA and not a Lychrel proof.

Finite cofinal family partition: every old cofinal edge has SOME refined cofinal lift, not necessarily every source fiber. The per-fiber descending rank condition suffices for any finite profile product. The finite-path-to-denial relation is equivalent to exclusion by greatest cofinal-closed allowed terminal kernel; every finite observation has some cofinal actual seed cell. A bad cofinal actual cell proves any candidate eventually dependent on this observation fails checkSparseRepair. Conversely a surviving cofinal terminal kernel means this particular cofinal method cannot refute it, not a passing original certificate.

Scalar diagnostics ONLY (not theorem): exact compact223 + min1 head12 has 226 reachable prefix joint states; only old state6 splits into min1={1,2,3}, old22 into {1,3}; old rank descent fails in nine allowed cofinal cells. Full new rank max5, all cofinally realized cells blocked in scalar run. Concrete proof pending. Full semantic depth1 product 622 states, depth2 product 823 states, both max rank6; these are diagnostics only.

Verification commands: lean -DwarningAsError=true -o <Module>.olean <Module>.lean; lean4checker -v <Module>; lean -DwarningAsError=true AuditProfileCofinal.lean. All compile/replay/import separately serial, no provider rebuild.

Exact pins:
```
7b7cc21fc72244ac2a9ac7deb1f1b75cb74016a3406d3b6ae96be5f404f77b92  ProfileCofinal.lean
a8ce19393a866836fbca35de5f6d1819ae19b59edf5c94b7fef5ae1d9c422b2f  ProfileCofinal.olean
59a96ab0ef6d8f0559e278fb62bd838bd87519707391bf480b997eaaa084312d  ProfileActual.lean
4d60fbb7d5fde107bfad3fbd2542a040baca886b5cbad66258f9e25bfd75bc3f  ProfileActual.olean
44a52b89e40fdd78071388caa6d0e4e8f6e30adc5f14beefd49fbc19475eb161  AuditProfileCofinal.lean
1f97820f6b29d269cbfac77d0a3201a187c39ef9c7460822d63b28fc9b0d4d45  AuditProfileCofinal.log
 1 ProfileCofinal.replay.log
 1 ProfileActual.replay.log
 2 total
```
