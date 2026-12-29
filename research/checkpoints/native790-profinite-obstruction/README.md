# Native #790 exact finite right-congruence and profinite obstruction reduction

- Every finite right congruence on pair-prefix words has a same-size original DFA skeleton realizing its exact equality, by chosen representatives and swapping its empty-prefix color to state 0. Center stays separate. No checker iff every finite right congruence has quotient seed-to-immediate-bad path iff every congruence has checked compact negative certificate.
- Finite products yield directed refinements; no checker iff EVERY finite family of observers has a single joint physical-edge stitching (literal Step on each edge, joins agree in all listed keys, final BadWitness). Words may depend on the chosen finite family.
- Full profinite point condition defined as finite joint physical realizability of projections. Closure of Step/bad defined by exact literal original witnesses matching every finite list of observers, not arbitrary assignments. Finite coherent closure path from seed point to bad closure is sufficient for no-checker; not claimed to lift to actual trajectory. Key-projection compatibility automatically follows from finite joint physical realization.
- Explicit countable refining COFINAL tower for PHYSICAL observations: enumerate all finite transition tables on actual finite 19 pair symbols0..18 at each state size, then cumulative finite products. Other Nat labels set to zero; not cofinal for arbitrary illegal labels. Every original DFA is physically refined by some level, center retained. No checker iff each tower level obstructed. Generic countable finite cofinal pruning yields inverse limit under nonempty finite candidate pools and goodness-preserving projections, needing no surjectivity.
- Apply compactness to exact padded quotient path vectors under a UNIFORM finite length bound L: a coherent family of vectors of L+1 keys exists along refining tower; each step is actual physical quotient edge or literal key equality stutter; final exact bad-class witness. Existence sufficient for no-checker (indeed any cofinal levelwise bad reach condition suffices). Uniform L NOT shown from no-checker. Abstract bounded directed line tower proves paths at every level may have unbounded minimal length, even under edge/stutter-preserving projection; not original arithmetic.
- Actual conditional incompatibility theorem: for every B≥1, construct explicit finite bounded-prefix congruence (physical pair words length≤B stored exactly, invalid/overflow absorbing unknown). If seed outside NumericBad, no valid obstruction for this particular refined skeleton can have ALL real source, target, final bad witness pair lengths≤B. All bounded joins would be literal equalities and propagate actual NumericBad to seed. Thus if no checker AND 196 Lychrel, across refinements arbitrarily large real witness pair lengths are forced, independent of possible quotient path length. Neither premise proved, no unconditional lower bound on any individual skeleton, no actual trajectory, no Lychrel/P196 verdict.

Lean4.19.0 commit 6caaee842e94, strict source compile and official same-object checker both exit0:
lean -DwarningAsError=true -o ProfiniteObstruction.olean ProfiniteObstruction.lean
lean4checker ProfiniteObstruction
Direct exact provider ShortObstruction commit ce45f92d7482611fe1174d2763bf37536e48eab1, source SHA256 8d09457d70f530edb93888d9e5dc94e3ae8dee08909c617da7f8fcca20f3e976, object 1484668257552f75cc7789077cd5e51b43760c260b30cfe9d69803b31abebe1e.
CofinalCounterModes source SHA256 027a6c882267af3d9bd97621fce1e9896807b48709661b8fc205c536f4de66e4, object 0a8f2387bc721c8796c604c639761a9f22e8c94413cb053b28ef698e135713cc.
Narrow author replay only, no fresh provider recompilation or global replay claim.

Source SHA256 fac6bea8cecaaa98bdf7d2a936b29f55229cf64d7187d11097cc2efbb69739c0
Object SHA256 d3f42d64ecb52ff7ef278c87da9c97e468b93d7e9b7c94165fd875153351c3a6
gzip -n object SHA256 610346a8380838a95e2de2bef2738eb9655e4fc22617d6ad8f2a4f8cb76ee6c5
Compile log SHA256 2ffac721c5f8190b6ef009b247170520e636850ddb95c01408395ccfd62d75aa
Replay log empty SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
85 principal endpoint axiom lines:
```
'Native790.ProfiniteObstruction.toy_project' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.toy_trace_length' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.toy_trace_exists' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.toy_no_uniform_bound' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.physicalProject_edge' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.physicalProject_reach' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.physicalProject_bad' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.physicalProject_obstructed' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.tableOf_step' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.tableOf_run' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.tableOf_physical' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.stage_contains' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.countableObs_stage' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.countable_physical_cofinal' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.actual_tower_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.actual_tower_suffices' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.no_checker_iff_countable_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.ProfiniteObstruction.goodPrefix_back' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.boundedValue_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.goodPrefix_mem' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.boundedValue_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.indexCode_value' depends on axioms: [propext, Classical.choice]
'Native790.ProfiniteObstruction.indexCode_inj' depends on axioms: [propext, Classical.choice]
'Native790.ProfiniteObstruction.boundedCongruence_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.physical_goodPrefix' depends on axioms: [propext]
'Native790.ProfiniteObstruction.boundedKey_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.literal_bad_propagates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.bounded_witness_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.bounded_real_witness_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.ProfiniteObstruction.allN_outside_forces_unbounded_witnesses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.ProfiniteObstruction.raw_injective' does not depend on any axioms
'Native790.ProfiniteObstruction.rawProject_key' does not depend on any axioms
'Native790.ProfiniteObstruction.raw_seed_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.rawEdge_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.rawEdge_project' does not depend on any axioms
'Native790.ProfiniteObstruction.rawBad_project' does not depend on any axioms
'Native790.ProfiniteObstruction.rawTrace_of_quotient' does not depend on any axioms
'Native790.ProfiniteObstruction.rawTrace_project' does not depend on any axioms
'Native790.ProfiniteObstruction.rawTrace_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.rawTrace_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.rawTrace_reach' does not depend on any axioms
'Native790.ProfiniteObstruction.vecPool_mem' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.goodPath_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.goodPath_project' does not depend on any axioms
'Native790.ProfiniteObstruction.trace_stutters' does not depend on any axioms
'Native790.ProfiniteObstruction.goodPath_of_bounded_quotient' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.bounded_tower_compactness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.goodPath_obstructed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.coherent_tower_suffices' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.lower_good' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.extendible_good' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.extendible_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.extendible_next' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.tower_inverse_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.witness_joint' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.joint_one_reach' does not depend on any axioms
'Native790.ProfiniteObstruction.no_checker_iff_finite_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.stepClosure_physical' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.badClosure_physical' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.closure_step_project' depends on axioms: [propext]
'Native790.ProfiniteObstruction.closure_reach_project' depends on axioms: [propext]
'Native790.ProfiniteObstruction.closure_bad_project' depends on axioms: [propext]
'Native790.ProfiniteObstruction.coherent_limit_suffices' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.closure_projection_compatible' depends on axioms: [propext]
'Native790.ProfiniteObstruction.left_pack' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.right_pack' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.join_left' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.join_right' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.common_projection' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.common_refines' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.keyProject_edge' does not depend on any axioms
'Native790.ProfiniteObstruction.keyProject_reach' does not depend on any axioms
'Native790.ProfiniteObstruction.keyProject_bad' does not depend on any axioms
'Native790.ProfiniteObstruction.obstructed_iff_no_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.keyProject_obstructed' does not depend on any axioms
'Native790.ProfiniteObstruction.no_checker_iff_all_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.all_right_compact_certs_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.swap_involutive' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.swap_injective' depends on axioms: [propext, Quot.sound]
'Native790.ProfiniteObstruction.rep_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.skeleton_start' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.skeleton_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.skeleton_run_from' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.skeleton_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.ProfiniteObstruction.skeleton_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```
