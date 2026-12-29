# Native #790 joint three-rule conflict coloring

Original physical crossed words: direct coefficients ≤9, all coefficient residues ≤3 (one-step bad), growth with head residue ≤8 and adjacent residues sum≤7 (one-step bad). For all **nonempty** prefixes, exact sufficient-rejection semantics admit 12 profiles:
- Four D/R flag combinations when not growth-capable.
- Eight last residues 0..7 when growth-capable. Original growth+head residue≤8 iff head≥10. Prefix adjacency and reflected middle seam are exact. Such prefixes cannot be direct-low; if residue-low, the suffix residue rule is subsumed by growth-tail check.
Same profile gives identical crossed rejection on every suffix, so accepted-diagonal graph of the three rule-generated edges is 12-colorable independent of widths or times. At most one extra color for the empty cut (all empty cuts have same original state); no claim 13 is sharp. Physical abstract clique of 12 nonempty cuts with all crossings physical, every diagonal escaping these three rules, and every pair crossed-rejected proves **sharpness at the rule-language level** (kernel decide, not native_decide). Those diagonals need not satisfy full Safe+Closed, not actual196 and no 12-state lower bound asserted. Cannot prove all-N by arbitrarily large chromatic number of these sufficient crossed-rejection edges alone; no all-N theorem/P196 resolution.

Lean 4.19.0 commit 6caaee842e94, strict source compile + same-object official replay both exit0:
lean -DwarningAsError=true -o JointCrossColor.olean JointCrossColor.lean
lean4checker JointCrossColor
Original direct import LiteralGrowthReject (provider #625 independently replayed 895afb5503c8364aaec7415a5395e366e6b61d22): exact local source sha256 b8096528e3f274544ce7f0768d04dc2c54fd1ee7af289681fd30a0776ec04a4b; object bea23dc5be0ff7a4936e3556e4a4ade63160aea25c9341c4d60002027c3bbc47.
Primary imported support LiteralGrowthCarry source b545a755ce6bb7ad662ede38b0af52aaf195d4e8fc14ca15db45d80fbce0413a, object a5d9d21ceaa23458f587093c1c59a3fbe4ccf83a137f87a9f47cffd998d07adb.
LiteralOneCopyEnvelope source 38612567b0d11bc7e16438f6e7180deb71394d263002270697cfd18817686, object 9c745c01ffba0f81c5c6995b0198936e1dbc9485fb825c209240a31db82c0d67.
Narrow author replay only, no new provider recompilation or global replay claimed.

Source SHA256 034dd9f4a1103b64e972e17b612990c03aafb17dc56aec45fc2b63cd44e69ec5
Object SHA256 d0782a9069622f27ab5aad74c10392efdfc879410b5bcc1225b116b0fe202623
gzip -n object SHA256 f1c7afc91ba92dc61ebcc1e3c731141f0b2edf32ddc0de2d32b5f99eef518e5c
Compile log SHA256 c00d75383d1fffdf9fff05fae253e44a55c6be57f4942375ca1bb0f04b091e2d
Replay log empty SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
28 principal endpoint axiom lines:
```
'Native790.JointCrossColor.abstract_joint_cross_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.JointCrossColor.total_cross_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.JointCrossColor.sharp_color_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.JointCrossColor.adj_of_getD' depends on axioms: [propext, Quot.sound]
'Native790.JointCrossColor.physical_growth_gate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.JointCrossColor.center_pred_iff' depends on axioms: [propext]
'Native790.JointCrossColor.sharp_physical_clique' depends on axioms: [propext]
'Native790.JointCrossColor.growthCross_split' depends on axioms: [propext, Quot.sound]
'Native790.JointCrossColor.G_not_D' depends on axioms: [propext, Quot.sound]
'Native790.JointCrossColor.G_residue_subsumed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.JointCrossColor.reject_G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.JointCrossColor.reject_not_G' depends on axioms: [propext, Quot.sound]
'Native790.JointCrossColor.color_same_reject' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.JointCrossColor.growth_head_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.JointCrossColor.crossed_head' does not depend on any axioms
'Native790.JointCrossColor.growth_cross_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.JointCrossColor.reject_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.JointCrossColor.joint_reject_cross_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.JointCrossColor.joint_cross_coloring' depends on axioms: [propext, Classical.choice, Quot.sound]
'Native790.JointCrossColor.adj_append' depends on axioms: [propext]
'Native790.JointCrossColor.adj_reverse' depends on axioms: [propext]
'Native790.JointCrossColor.adj_wrap' depends on axioms: [propext]
'Native790.JointCrossColor.growthTail_bound' depends on axioms: [propext, Quot.sound]
'Native790.JointCrossColor.all_residue_adj' depends on axioms: [propext, Quot.sound]
'Native790.JointCrossColor.all_residue_head' depends on axioms: [propext]
'Native790.JointCrossColor.all_residue_last' depends on axioms: [propext]
'Native790.JointCrossColor.residue_middle' depends on axioms: [propext]
'Native790.JointCrossColor.residue_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
```
