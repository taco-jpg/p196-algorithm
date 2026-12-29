# Native790 TwoHeadSmallPreimage (checked)

Lean4.19.0 strict -j1 compilation and official same-object lean4checker replay exit0; 23 principal theorem axiom endpoints, only permitted axioms. Imports #625 growth palette/prefix rewrite/alias/executable providers and Native790 TwoHeadDiagnostic 5186c38a3f2c9d476f59822b8b829037849f9956.

Exact reentry preimage: original physical canonical stable source C with left length>2 lands at normalized left length≤2 iff actual growth g=1 and all coefficients after the first are in the source phase palette {6,15} or {12,3}. For literal left a::b::B this is exactly palette tail AND 10≤a+b/10. Growth source all palette -> singleton [6] in target phase12 or [3] in target phase6. Nonpalette head gives exact two-symbol formula [a%10+1,(b+a/10)%10+(a+b/10)%10]. Head≥10 yields [a−9,a−3] phase12 or [a−9,a−6] phase6; special head9 yields [10,5] phase12 / [10,2] phase6. Original carry and full normalized prefix preserved, not independently chosen.

New temporal restrictions: growth output last coefficient is 5..16 (source phase6) or 2..13 (source phase12) hence never next marker. A large→small collapse cannot follow another growth. In fact, whenever both precursor steps exist, original overflow word must be 0,0,1. Exact causal endpoint chain of the two preceding flat steps, with linked Segment low bits and trim=1 each: starting phase6 last8/low1 → phase12 last17/low0 → phase6 marker15 → growth collapse; starting phase12 last10/low0 → phase6 last1/low1 → phase12 marker3 → growth collapse. This is a useful explicit reachability/seam gate, no assertion it cannot be reached.

Countercontrols: arbitrary legal canonical left [10,15^(n+2)] phase6 collapses in one growth to [1,7] phase12 (arbitrary width), so general width barrier is false. Legal virtual [6,16,1]/6 (no palette suffix)→[13,12,3]/12→[4,7]/6 shows the simple tail-free invariant is not inductive. Neither control is shown reachable from a two-symbol start. Actual autonomous two-symbol start [7,10]/6 has leftAt6=[13,6,7,15,15]/6 and leftAt7=[4,10,13,13]/12, genuine shrink after leaving width2, but not reentry to width2. Thus no general width monotonicity even for two-starts; narrower all-time no-reentry of that class still open. No broader scan, no assertion actual 196 or full cycle.

Source SHA256 bbb3af54ac5b2f9fccaaf9d16e0893d85279fa69d53115ace0f565f65a36374d; object b639dc5b587d7b5f6e68ba5955b35b2442c40f1457a3bc3b7f2ae51dd8c0e591; gzip 0192b99638e2db038a00c2e30e98bd985ef691b888df7fd575d5b92521e374a8. Same-object official checker, not independent replay of all dependencies.

Axioms:
```
'Native790.TwoHeadSmallPreimage.small_target_iff_growth_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadSmallPreimage.small_target_two_port_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadSmallPreimage.nonpalette_head_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadSmallPreimage.all_palette_head_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadSmallPreimage.small_target_images' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadSmallPreimage.reverse_palette_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadSmallPreimage.segment_growth_delay_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadSmallPreimage.growth_last_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadSmallPreimage.growth_last_not_next_marker' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadSmallPreimage.two_step_reentry_requires_flat_then_growth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.TwoHeadSmallPreimage.flat_special_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadSmallPreimage.flat_marker_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadSmallPreimage.two_step_collapse_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadSmallPreimage.longControl_physical' depends on axioms: [propext, Quot.sound]
'Native790.TwoHeadSmallPreimage.longControl_canonical' depends on axioms: [propext]
'Native790.TwoHeadSmallPreimage.longControl_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.TwoHeadSmallPreimage.flatGrowth_ready' does not depend on any axioms
'Native790.TwoHeadSmallPreimage.flatGrowth_canonical' depends on axioms: [propext]
'Native790.TwoHeadSmallPreimage.flatGrowth_tail_free' depends on axioms: [propext]
'Native790.TwoHeadSmallPreimage.flatGrowth_exact' does not depend on any axioms
'Native790.TwoHeadSmallPreimage.genuine_two_head_shrink' depends on axioms: [propext, Quot.sound]
'Native790.TwoHeadSmallPreimage.three_step_collapse_requires_two_flats' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.TwoHeadSmallPreimage.three_step_collapse_exact_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```
