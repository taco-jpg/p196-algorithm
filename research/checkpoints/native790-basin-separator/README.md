# Native #790 original regular bad-basin separator and stabilization

Exact all-depth NumericBad from previous checked DepthResidualColor. Results:
- NumericBad is backward closed under original Step, complement forward-invariant. For Closed M, Safe iff accepted language avoids whole NumericBad basin; original checker existence iff some REGULAR forward-invariant predicate contains mandatory actual orbit and is disjoint from basin. Regular separation alone without forward invariance is not asserted sufficient.
- If basin regular, complement of its original DFA is a checker iff seed is outside basin; exact physical legality intersection by existing physicalMonitor (3-state factor) preserves contract. Seed outside basin iff Lychrel196.IsLychrel 196 via explicit canonical 196 and previous exact numeric bridge (initial nonpalindrome existing theorem). Therefore under regularity, checker exists iff 196 Lychrel. CONDITIONAL; neither regularity nor Lychrel proved.
- Fixed original DFA transition skeleton, key=(prefix state, original Option Nat center), exact existential Step edges. All physical keys in pool of 11*N (11 exact center masks); seed reach cannot leave finite key pool. Some final mask gives checker iff seed quotient cannot reach immediate physical bad class, equivalently all-depth basin class. Reachability mask is least closed seed-containing mask (classical existence, not a computed search or certificate).
- Exact original DFA for BadBy d with at most 2^countStates(d)+1 states (reserve state zero for literal start; use code right-congruence and representative). Global adjacent-depth equality, equivalently BadBy(d+1) subset BadBy(d), iff entire NumericBad equals BadBy(d); then basin regular and explicit finite depth complement candidate iff seed not in that depth language. No global height claimed.
- If no checker AND 196 Lychrel, basin nonregular. Nonregularity alone not converse; abstract nonregular equal-runs language plus identity dynamics and regular singleton seed is concrete verified logical countermodel, NOT original arithmetic. Under hypothesis 196 Lychrel actual orbit has no depth hits at any depth; this offers no global stabilization. Abstract decrement chain with isolated seed: actual empty intersections, strictly increasing global depth. No Lychrel/P196 verdict and no actual nonregularity claim.

Lean4.19.0 commit 6caaee842e94. Strict source compile + same-object official checker both exit0:
lean -DwarningAsError=true -o BasinSeparator.olean BasinSeparator.lean
lean4checker BasinSeparator
Direct original imported provider DepthResidualColor in detached commit 92da9631c705d49cb9e7a9ad3bea49a766ac48dc, source SHA256 c330a9d5f71d91af817974adac80b20abd29e07c25d9f0b2ba9039a564000e7d, object 70f85bcb323095ba139b13b777095223963e2d9382573a5ef5efbe81e19c30c7. Exact imported environment includes original physicalMonitor/restrictPhysical, UnaryExponentPeriod.unary_repeat, and NoPalindromeThrough100 prior seed proof. Narrow author replay only; no fresh provider recompilation or global replay claim.

Source SHA256 007893cd67e8cd8374df810886940d57ecf4588d27186e0ffe9810a72cce0407
Object SHA256 090d309a7097d01e6de400f6a6b5ee6de6aa4acb3c11218d342d3a07c57b79a9
gzip -n object SHA256 33e0fa6bf96e6aceb1aeebf57497b6c805e7501125a81e0c367beea0854f4eea
Compile log SHA256 702e1ad01b7fd18edc3a6bcdb1b87b8f1e297525d35fc534489a1301eaba7546
Replay log empty SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
64 principal printed endpoints:
```
'Native790.BasinSeparator.legalCenters_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.keyPool_length' depends on axioms: [propext, Quot.sound]
'Native790.BasinSeparator.physical_key_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.quotient_edge_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.quotient_reach_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.no_checker_lychrel_nonregular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.actual_step' depends on axioms: [propext, Quot.sound]
'Native790.BasinSeparator.seed_outside_actual_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.lychrel_actual_depth_stabilized' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.equalRuns_nonregular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.singleton_dead' depends on axioms: [propext, Quot.sound]
'Native790.BasinSeparator.singleton_seed_exact' depends on axioms: [propext, Quot.sound]
'Native790.BasinSeparator.singleton_seed_disjoint' depends on axioms: [propext, Quot.sound]
'Native790.BasinSeparator.toy_nonregular_basin_regular_separator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.BasinSeparator.toy_within_recursion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.toy_actual_stable_global_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.code_right_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.depthColor_right_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.representative_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.encode_color_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.representative_color' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.representative_start' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.encode_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.encode_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.depthDFA_run_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.depthDFA_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.finite_depth_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.badBy_mono_one' does not depend on any axioms
'Native790.BasinSeparator.badBy_mono' does not depend on any axioms
'Native790.BasinSeparator.stabilization_forever' does not depend on any axioms
'Native790.BasinSeparator.stabilization_basin_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.stabilization_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.stabilization_checker_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.checker_actual_all_depth_absent' depends on axioms: [propext, Quot.sound]
'Native790.BasinSeparator.key_skeleton' does not depend on any axioms
'Native790.BasinSeparator.quot_reach_trans' does not depend on any axioms
'Native790.BasinSeparator.quotient_badBy_path' does not depend on any axioms
'Native790.BasinSeparator.quotient_basin_avoid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.reachableMask_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.reachableMask_accepts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.reachableMask_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.reachableMask_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.reachableMask_safe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.same_key_same_accept' does not depend on any axioms
'Native790.BasinSeparator.mask_accept_key' does not depend on any axioms
'Native790.BasinSeparator.mask_reach' does not depend on any axioms
'Native790.BasinSeparator.fixed_skeleton_checker_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.reachableMask_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.basin_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.complement_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.badWitness_basin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.forward_closed_iff' does not depend on any axioms
'Native790.BasinSeparator.safe_basin_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.checker_iff_regular_invariant_separator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.BasinSeparator.checker_seed_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.complement_run' does not depend on any axioms
'Native790.BasinSeparator.complement_accepts' does not depend on any axioms
'Native790.BasinSeparator.regular_basin_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.regular_basin_legal_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.regular_basin_checker_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.canonical196' does not depend on any axioms
'Native790.BasinSeparator.seed_fold196' does not depend on any axioms
'Native790.BasinSeparator.seed_outside_iff_lychrel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.BasinSeparator.regular_basin_checker_iff_lychrel' depends on axioms: [propext, Classical.choice, Quot.sound]
```
