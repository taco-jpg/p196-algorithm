# Native #790 fixed-depth numerical rejection residual bound

For D≥1 the exact original folded language of words whose positive canonical digit preimage reaches a numerical palindrome within the next D reverse-add steps has an explicit partial NFA with 3*(46^D-1)/45 enumerated states. Every canonical preimage of a fixed folded word has the same positive-step hit predicate; the existential physical realization is exact. D in prose equals Lean d+1. Base original BadWord predecessor criterion has 3 NFA states (start, low, eleven), preserving the head and original lawful center. Each preimage through the original 46-state table costs multiplicative factor 46: every input pair emits exactly one pair, and the original optional terminal extra is fed before the output center. Exact graph-to-Step and Step-to-graph correspondence, including physical legality. Union with base before each depth gives m(0)=3, m(d+1)=3+46*m(d), closed form 45*m(d)+3=3*46^(d+1). No recursive determinization; one reachable subset at the end gives finite color type Fin (2^m(d)). Equal color gives equal rejection after every suffix. For original Closed+Safe diagonals all such conflict edges force different colors, so no unbounded chromatic lower bound at a fixed D (not a tight bound; 3,141,6489 NFA states for D=1,2,3). Same generic preimage and residual-color theorem applies to any fixed finite composition with a finite recognized target. The all-depth union equals original NumericBad exactly, but no bound independent D; a growing-depth argument remains possible. Numeric instance 19→110→121: folded [10],none outside D=1 and inside D=2, kernel decide. No P196 verdict, no actual growing-depth occurrence, no all-depth regularity claim.

Lean4.19.0 commit 6caaee842e94, strict source compile and same-object official checker both exit0:
lean -DwarningAsError=true -o DepthResidualColor.olean DepthResidualColor.lean
lean4checker DepthResidualColor
Direct original provider pins (narrow replay only; no fresh provider recompilation or global replay):
LiteralGrowthReject source sha256 b8096528e3f274544ce7f0768d04dc2c54fd1ee7af289681fd30a0776ec04a4b, object bea23dc5be0ff7a4936e3556e4a4ade63160aea25c9341c4d60002027c3bbc47 (#625 verified 895afb5503c8364aaec7415a5395e366e6b61d22).
NumericBridge source sha256 1977b75eedb6713af9ef1c5bb4247df3820dbc1afb2b2d176aebfd99f7b08f51, object 1d30d13310bf54c0ce4983de1142fd7544ee7d542472389191c061d9abebd220.
Exact original definitions consumed through this local imported environment: Table.states/edges/terminals, original Segment.finish, actual_output, step_palindrome_iff, representation_next, valid_word_realizable, original Step/BadWord/NumericBad.

Source SHA256 c330a9d5f71d91af817974adac80b20abd29e07c25d9f0b2ba9039a564000e7d
Object SHA256 70f85bcb323095ba139b13b777095223963e2d9382573a5ef5efbe81e19c30c7
gzip -n object SHA256 8d7e9ba12f3944f0154051b272ad5a19fd092ceb7935f38a4c15f8a35c67249b
Compile log SHA256 30d5186331570aca6814db8174e1196d79de9f024952d5c5297196f54251c969
Replay log empty SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
48 printed principal endpoint axiom lines:
```
'Native790.DepthResidualColor.canonical19' does not depend on any axioms
'Native790.DepthResidualColor.original_two_step_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.physical_badBy_numeric' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.all_depth_numeric_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.bits_bound' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.bits_injective_length' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.depth_same_color' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.finite_color_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.small_depth_counts' does not depend on any axioms
'Native790.DepthResidualColor.folded_unique' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.fold_congr' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.next_fold_congr' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.step_unique' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.canonical_bad_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.canonical_depth_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.sum_path_inl' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.sum_path_inr' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.sum_accepts' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.depth_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.depth_count' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.count_closed_form' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.badBy_rejected' does not depend on any axioms
'Native790.DepthResidualColor.depth_conflict_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.depth_code_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.bad_path_low' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.bad_path_eleven' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.bad_path_start' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.center_getD_low' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.center_getD_eleven' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.badWitness_cases' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.bad_machine_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.poolProd_mem' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.poolProd_length' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.table_state_count' does not depend on any axioms
'Native790.DepthResidualColor.table_initial_mem' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.preimage_count' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.preimage_path_iff' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.tail_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.table_walk_index' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.step_tail' depends on axioms: [propext, Quot.sound]
'Native790.DepthResidualColor.preimage_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.path_append' does not depend on any axioms
'Native790.DepthResidualColor.path_split' does not depend on any axioms
'Native790.DepthResidualColor.reachable_mem' does not depend on any axioms
'Native790.DepthResidualColor.code_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.code_same_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.code_same_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.DepthResidualColor.conflict_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
```
