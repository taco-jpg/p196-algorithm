# Native #790 virtual cap mixed conflict graph and chromatic certificate

Consumes #625 checked common-residue crossed rectangle, not arithmetic edge construction.
- CrossHit C d e = ∃ fixed-depth check true for mixed left_d/right_e; exact original finite bad witness at time j on exponent m≥2j+1 (linear horizon). A late finite bad on one arbitrary exponent does not suffice.
- AnchorHit N r C d e adds actual late FiniteBad at any time j, provided positive exponent m≥N and exact LEFT depth anchor residue offsetResidue N(m+2*d)=r. Same matched original limitColor excludes both edge orientations. Graph directed witnesses symmetrized; original positive physical etc via provider. The left-shift condition matters: stronger later right-anchor provider is a separate orientation/graph, not a claim that unrelated shifts coincide.
- Global graph proper coloring with N*timePeriod N colors; timePeriod chosen to preserve parity and (2d)%N!. N≥4 period=N!/2 since 4|N!; small color counts N1→2,N2→4,N3→18. This is safe upper bound, not claimed optimal (horizon-only can exploit later smaller-color provider).
- CompatibleEdge restricts to same parity and 2d mod N! (equiv same phase and time color under stable virtual evolution): original prefix DFA state gives only N colors. N+1 compatible clique or arbitrary finite induced graph of chromatic>N suffices. Global graph uses N*timePeriod bound. Every LongSix hypothetical checker supplies one actual fixed P and one anchor r with such global proper coloring.
- Explicit independent finite witness verifier checkRecord: valid vertex indices/depth inequality, orientation, either threshold check or literal finite bad at anchored exponent. Sound AND complete representation of edges. Finite exhaustive checkNoColor matches no finite K-color assignment for listed finite graph. verifyGraph/verifyCompatibleGraph sound; existence of cert for any finite induced high chromatic graph or clique proven. verifyAllProfiles and verifyCompatibleAll exclude exact N under LongSix if all possible P,r certificates verify. No enumeration/search or arithmetic edge witnesses carried out.
- Finite color implies cofinal independent color class. Abstract odd clique/even independent graph proves cofinal independent set does not imply finite global colorability. Generic countable graph compactness via prior finite tower implies no global K-color ⇒ some finite prefix no-color; no cofinal independent ⇒ finite certificate at any fixed K, nonconstructive vertex bound. Actual occurrence/edge supply and all-N unresolved; no optimal bound/actual bad family claimed.

Lean4.19.0 commit 6caaee842e94. Strict source compile -j1 and official same-object checker both exit0:
lean -j1 -DwarningAsError=true -o CapCrossGraph.olean CapCrossGraph.lean
lean4checker CapCrossGraph
Direct provider LiteralLimitRectangle checked #625 9935c9d170fb4af70b7d8ee3224b9f2a871069f3; source SHA256 d50e92e79369820342a69e8a9126d5de2962eaf622d06808168eb066ad6b22a0 object b68049cbed43e6147fae9d6ec01c3059eefa14ec7b01f4b3e6c78718dc0f3b4e.
LiteralLimitLedger source SHA256 4ad8546062c856f0fbd072d8a2e4b05316e5d813756a5abdf2fa722dc36912bc object 9ceef9a6759e62013aef46c36523093e1e322972a9c5d4674a4567f410ee2c6b.
ProfiniteObstruction prior commit 107bbe34e8482229e9145b04bcb1baeb853f1d9f source fac6bea8cecaaa98bdf7d2a936b29f55229cf64d7187d11097cc2efbb69739c0 object d3f42d64ecb52ff7ef278c87da9c97e468b93d7e9b7c94165fd875153351c3a6. Narrow replay only, no fresh provider compilation or global replay.
Source SHA256 018687bf080b62a7601ba1ca7035e13aab68bf7ae9474c3bbd1a4bcd19cef018
Object SHA256 afb3d2cd57ef1c528a147ba3bd28b5c6f007880d7d6de11654edceca03765353
gzip -n object SHA256 df53146daa806adfeae4f0846a67744b0dab47b130a3e220e5028ff3e5bf551d
Compile log SHA256 57f234945e375505012490f8542584b8a9ce8760044bd464404ae7dd83bf22d5
Replay log empty SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
57 principal endpoints:
```
'Native790.CapCrossGraph.goodColoring_mem' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.take_getD' depends on axioms: [propext]
'Native790.CapCrossGraph.goodColoring_take' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.tower_color_agrees' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.all_prefix_colorable_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.no_global_color_finite_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.no_cofinal_independent_finite_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.CapCrossGraph.compatible_cofinal_failure_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.CapCrossGraph.compatibleRecords_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.compatibleRecords_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.finite_compatible_high_chromatic_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.CapCrossGraph.finite_compatible_clique_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.CapCrossGraph.symbol_same_iff_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.compatible_prefix_proper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.same_time_period_compatible' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.longSix_compatible_colored' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.compatible_clique_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.verifyCompatible_obstruction' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.verifyCompatibleAll_no_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.pickRecord_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.pickRecord_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.inducedEdges_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.inducedEdges_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.finite_induced_high_chromatic_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.CapCrossGraph.finite_clique_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.checkRecord_sound' depends on axioms: [propext]
'Native790.CapCrossGraph.checkRecord_complete' depends on axioms: [propext]
'Native790.CapCrossGraph.vecPool_spec' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.assignment_of_color' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.color_getD' depends on axioms: [propext]
'Native790.CapCrossGraph.checkNoColor_sound' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.checkNoColor_complete' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.checkNoColor_exact' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.verifyGraph_obstruction' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.verifyAllProfiles_no_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.finite_color_cofinal_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.anchor_cofinal_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.anchor_clique_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.toy_cofinal_independent' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.toy_not_finite_colorable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.longSix_graph_colored' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.longSix_no_N_of_no_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.longSix_no_N_of_no_cofinal_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Native790.CapCrossGraph.crossEdge_symm' does not depend on any axioms
'Native790.CapCrossGraph.crossHit_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.anchorEdge_symm' does not depend on any axioms
'Native790.CapCrossGraph.finiteBad_rejected_ready' does not depend on any axioms
'Native790.CapCrossGraph.sameColor_no_anchorHit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.full_color_proper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.timePeriod_props' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.timePeriod_large' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.small_time_periods' depends on axioms: [propext]
'Native790.CapCrossGraph.timePeriod_fields' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.compressed_same_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.graphColor_proper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.CapCrossGraph.colorCount_large' depends on axioms: [propext, Quot.sound]
'Native790.CapCrossGraph.colorCount_small' depends on axioms: [propext]
```
