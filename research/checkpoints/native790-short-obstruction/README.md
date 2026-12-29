# Native #790 bounded fixed-skeleton obstruction and independent compact verifier

Given any original DFA N-state transition skeleton (initial state fixed 0, final mask irrelevant), prior exact BasinSeparator quotient-mask theorem: no completing Closed+Safe seed final mask iff reachable immediate bad quotient key. Here:
- Original quotient key=(prefix state, original lawful center); pool 11N. Generic labeled loop erasure on repeated *full keys* gives ≤11N keys on a shortest trace, ≤11N−1 edges.
- Real physical quotient edge witness: original 46-state Step carry × BOTH input/output DFA states, N². Loop erase repeated exact triple, retain original initial carry and literal terminal row (center, optional extra pair, output center). Source pairs+1≤46N², target pairs≤46N²; full real source decimal width <92N², target ≤92N² (width growth ≤1). Distinct source and output DFA endpoints retained, unlike earlier input-only trace shortening.
- Immediate BadWord class witness: exact 3-state partial bad NFA × original DFA, shorten with literal original center. Pair count+1≤3N, full width<6N. Both packed word witnesses are physically legal, not necessarily actual orbit.
- Independent executable Boolean verifyObstruction checks bounded source/target pair words, exact original Ready, stepWord, FiniteBad and quotient keys. Sound and complete obstruction iff no completing final mask for that fixed skeleton, without redoing search. Compact format stores only source words and final bad; verifyCompact recomputes each exact original target, verifies keys and lengths, sound+complete. ≤(11N)(46N²)+3N stored pair symbols (plus lawful center per stored word). Consecutive witnesses need agree ONLY on quotient key, not word or actual orbit epoch.
- Commuting projection from a fine skeleton onto/coherently into coarse maps exact key and Step witness and immediate bad key: verified obstruction transports fine→coarse, then re-shorten. No reverse implication asserted.
- Kernel-checked one-state sample CompactObstruction: donor [10],center18, stepWord target [1,10],none (computed; verifier checks original exact value), terminal bad [1],none. Donor≠seed and target≠bad. These are real physical virtual words, no actual trajectory claim; any 1-state completing final mask excluded. No all-N result.

Lean4.19.0 commit 6caaee842e94. Strict source compile and official same-object checker exit0:
lean -DwarningAsError=true -o ShortObstruction.olean ShortObstruction.lean
lean4checker ShortObstruction
Direct imported exact prior BasinSeparator in commit 45f1113ebf41f533e239884dc0916300ce5896e3; source SHA256 007893cd67e8cd8374df810886940d57ecf4588d27186e0ffe9810a72cce0407; object 090d309a7097d01e6de400f6a6b5ee6de6aa4acb3c11218d342d3a07c57b79a9.
LiteralThreeCopyBadWord provider #625 e70393c5f14ac8bf76656b0952a925d9ee08e1d2 referenced by provider; exact local source sha256 7d462f1ffd2f976fc4a97dc8c31a664831678ca151bd265ef813c13e112b2057; object 9656ec5ddc69b1ef1955bec52637559ed8e1571b9ccb230519b6dcc11aa099c9.
Narrow author replay only; no fresh provider recompilation or global replay claim.

Source SHA256 8d09457d70f530edb93888d9e5dc94e3ae8dee08909c617da7f8fcca20f3e976
Object SHA256 1484668257552f75cc7789077cd5e51b43760c260b30cfe9d69803b31abebe1e
gzip -n object SHA256 6d9f10b18fc2f8874c242cb99184174784aab27df1ee9569b7a6ae00645ad78a
Compile log SHA256 525254da3cc9e8b068ee18fe2378dec488a9ba5710f0c5b74645f9065622e452
Replay log empty SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
52 principal endpoint axiom lines:
```
'Native790.ShortObstruction.width_pair_center' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.step_width_bound' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.quotient_edge_short_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.quotient_bad_short_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.chain_targets_exact' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.expandCompact_valid' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.verifyCompact_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.verifyCompact_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.sourceMass_bound' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.compact_symbol_budget' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.oneCompact_checked' depends on axioms: [propext]
'Native790.ShortObstruction.project_run' does not depend on any axioms
'Native790.ShortObstruction.project_key' does not depend on any axioms
'Native790.ShortObstruction.project_edge' does not depend on any axioms
'Native790.ShortObstruction.project_reach' does not depend on any axioms
'Native790.ShortObstruction.project_bad' does not depend on any axioms
'Native790.ShortObstruction.project_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.oneCertificate_checked' depends on axioms: [propext]
'Native790.ShortObstruction.oneCertificate_stitched' does not depend on any axioms
'Native790.ShortObstruction.oneSkeleton_no_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.step_ready_iff' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.bad_ready_iff' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.checkWitnessChain_exact' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.verifyObstruction_exact' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.verifyObstruction_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.verifyObstruction_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.edgeMass_bound' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.obstruction_symbol_budget' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.badPool_length' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.badEdge_mem' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.bad_path_trace' depends on axioms: [propext]
'Native790.ShortObstruction.bad_trace_path' depends on axioms: [propext]
'Native790.ShortObstruction.quotient_bad_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.quotient_trace' does not depend on any axioms
'Native790.ShortObstruction.quotient_short_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.trace_witness_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.witness_chain_reach' does not depend on any axioms
'Native790.ShortObstruction.obstruction_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.trace_length' depends on axioms: [propext]
'Native790.ShortObstruction.trace_drop_to' depends on axioms: [propext]
'Native790.ShortObstruction.trace_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.nodup_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.trace_keys_mem' depends on axioms: [propext]
'Native790.ShortObstruction.trace_shorten' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ShortObstruction.trace_append' does not depend on any axioms
'Native790.ShortObstruction.fin_mem' depends on axioms: [propext]
'Native790.ShortObstruction.pairPool_length' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.pairEdge_mem' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.pair_init_mem' depends on axioms: [propext, Quot.sound]
'Native790.ShortObstruction.walk_to_pair_trace' does not depend on any axioms
'Native790.ShortObstruction.pair_trace_to_walk' does not depend on any axioms
'Native790.ShortObstruction.quotient_edge_short' depends on axioms: [propext, Classical.choice, Quot.sound]
```
