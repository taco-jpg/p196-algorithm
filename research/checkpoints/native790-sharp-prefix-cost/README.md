# Native #790 sharp radix bounded-prefix separation / conditional obstruction-width cost

Explicit original arithmetic skeleton N=19^B, transition a,x -> (19a+x) mod 19^B, start 0. Every legal physical pair prefix length≤B has canonical base19 value (positive first coefficient, digits 0..18; empty 0), exact no wrap. Prove injective via little-endian div/mod and positivity, inverse decode all 19^B values with legal head, length≤B. Same lawful center some2 works for every prefix including empty. Thus complete bounded PHYSICAL word separation (keys retain actual center) has **exact minimum 19^B states**, using fin_injective_le. This is a much stronger condition than original checker closure/safety, NOT a state lower bound on all checkers. No assertion 19^B necessary to force any particular obstruction width.

Under seed outside NumericBad, every valid obstruction for this explicit skeleton has at least one physical witness (source,target,final bad) with pair length>B; otherwise bounded joins would be literal and imply actual NumericBad seed. Under additionally no-checker, such cert exists; compact source-only format necessarily stores some source length≥B or final bad length>B because one exact Step increases pair width ≤1. Padded radix skeleton for every N≥19^B retains complete bounded separation; similarly conditional lower bound on real witness width for SOME explicit N-state skeleton, giving logarithmic scale B≤log_19 N, not asserted sharp among all possible obstructions. Neither premise proved (seed outside iff 196 Lychrel previously checked), no actual 196 path, no all-N verdict. Distinct from #625 deterministic cap trajectory and #629 observer hierarchy. No new cap occurrence claim.

Lean4.19.0 commit 6caaee842e94. Strict source compile -j1 and unchanged-object official checker exit0:
lean -j1 -DwarningAsError=true -o SharpPrefixCost.olean SharpPrefixCost.lean
lean4checker SharpPrefixCost
Direct prior provider ProfiniteObstruction commit 107bbe34e8482229e9145b04bcb1baeb853f1d9f; source SHA256 fac6bea8cecaaa98bdf7d2a936b29f55229cf64d7187d11097cc2efbb69739c0, object d3f42d64ecb52ff7ef278c87da9c97e468b93d7e9b7c94165fd875153351c3a6. Narrow author replay only; no fresh provider recompilation or global replay claim.
Source SHA256 2aa21e489271414057794c3e28190adb3b5e83b3dd2def3cf89d0dd903252540
Object SHA256 106f91255d29c60e9a83ae7377d322b1d17ea311e993f74915ab284b321d7477
gzip -n object SHA256 f9415690cc30fc2d2b1186873ba45237301c3dafe83d796c4386a154ee475e08
Compile log SHA256 e8b987eb905bc6083299486ff56fb74451e7b6b7cb0134b76cf7da2d4a748f6b
Replay log empty SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
28 principal endpoints:
```
'Native790.SharpPrefixCost.budgetProject' depends on axioms: [propext]
'Native790.SharpPrefixCost.budget_complete' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.separating_chain_literal' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.separating_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SharpPrefixCost.allN_budget_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SharpPrefixCost.prefix_append_digit' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.decode19_correct' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.radix_complete' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.bounded_separation_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SharpPrefixCost.exact_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SharpPrefixCost.radix_bounded_chain_literal' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.radix_bounded_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SharpPrefixCost.step_pair_bound' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.compact_source_to_edges' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.chain_edges_step' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.radix_compact_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SharpPrefixCost.allN_radix_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.SharpPrefixCost.canonical_tail' depends on axioms: [propext]
'Native790.SharpPrefixCost.little19_bound' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.little19_nonempty_positive' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.little19_injective' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.valid_reverse_canonical' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.value19_injective' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.value19_bound' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.value19_append' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.radix_run_append' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.radix_run' depends on axioms: [propext, Quot.sound]
'Native790.SharpPrefixCost.radix_key_separates' depends on axioms: [propext, Quot.sound]
```
