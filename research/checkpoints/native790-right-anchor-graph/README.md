# Native790 RightAnchorGraph (checked)

Lean 4.19.0, strict single-thread compile and official same-object lean4checker replay both exit 0. 26 principal printed axiom endpoints; only propext, Classical.choice, Quot.sound or no axioms. Imports CapCrossGraph (ca6b4e735220f186be13f4672f2fc104f32f3368) and LiteralSmallMixedClock provider (85580764a7b4b77b95545a24165070f211ad7b20).

RightHit is direct mixed-clock one-copy finite BadWord or arbitrary finite original BadWord on an exponent m≥N, m>0 with offsetResidue N (m+2*rightDepth)=r. Direct mixed-clock hit exactly equals old threshold CrossHit on physical stable inputs. Original hypothetical Closed+Safe DFA gives proper global 2N coloring, and N colors for same-parity edges (time residue equality not needed). Local record and finite high-chromatic/clique certificates sound and complete. Any global 2N noncolorability entails same-parity N noncolorability via extending disjoint parity palettes, hence a finite parity witness. Legacy compatible left-anchored edges embed, not arbitrary left anchored edges. All compact profile/residue certificates under LongSix exclude exact N. No arithmetic edges supplied, no actual occurrence or all-N claim. No assumption that both orientations accept the same exponent.

Commands: lean -j1 -DwarningAsError=true -o RightAnchorGraph.olean RightAnchorGraph.lean; lean4checker RightAnchorGraph (with original dependency LEAN_PATH).

Source SHA256 898304593470963120d580a99e16d472b12c41c7e3ff766a5c1680c0b379aec2; object SHA256 9b8a156ef7f13c009b9c389634207f7db4da56093b5637877f93cceb0e7c20fe; gzip SHA256 ef22a32bb8cef16bafe4e5d46de8b4fdcb65c51bf0f4da2ede2cca2d55ba59ba. Same object replay only, not claiming independent full provider replay.

Axiom log:
```
'Native790.RightAnchorGraph.rightEdge_symm' does not depend on any axioms
'Native790.RightAnchorGraph.same_small_no_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.small_proper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.parity_prefix_proper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.packedColor_proper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.checkRightRecord_sound' depends on axioms: [propext]
'Native790.RightAnchorGraph.checkRightRecord_complete' depends on axioms: [propext]
'Native790.RightAnchorGraph.verifyRightGraph_obstruction' depends on axioms: [propext, Quot.sound]
'Native790.RightAnchorGraph.pickRightRecord_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.pickRightRecord_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.rightInducedEdges_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.rightInducedEdges_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.finite_right_induced_high_chromatic_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.RightAnchorGraph.finite_right_clique_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.verifyParity_obstruction' depends on axioms: [propext, Quot.sound]
'Native790.RightAnchorGraph.parityRecords_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.parityRecords_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.finite_parity_high_chromatic_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.RightAnchorGraph.finite_parity_clique_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.crossHit_iff_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.compatible_left_into_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.verifyRightAll_no_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.RightAnchorGraph.parity_coloring_extends' depends on axioms: [propext, Quot.sound]
'Native790.RightAnchorGraph.right_global_failure_implies_parity_failure' depends on axioms: [propext, Quot.sound]
'Native790.RightAnchorGraph.parity_failure_has_finite_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.RightAnchorGraph.global_certificate_implies_parity_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
