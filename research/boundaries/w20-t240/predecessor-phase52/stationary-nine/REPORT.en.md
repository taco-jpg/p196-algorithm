> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/stationary-nine/REPORT.md). The [preserved original](REPORT.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Nonadvancing clock-one nine tails

Status: SOURCE REVIEWED; compilation, official replay and endpoint audit pending.

For clock t=1 and advance t=0, raw cell d becomes destination cell d. Write actual source low/high carries at d as1-b,b, with b a bit. If source coefficient d-1 is9 and actual target high inlet d equals b, the next source coefficient is9 and the same carry identities propagate inward.

Induction on width-d reaches the actual source endpoint. Existing edge_physical_data equates both source terminal carries to the same scalarCarry t, contradicting their complementary values. Target normalization time u is arbitrary; d=width is included without an extra cell.

The seven private normalization/getD helpers are copied unchanged from accepted MovingNineTail blobbb385ba8, which credits JointPhysical. No new-result credit for those helpers. Accepted moving source stays unchanged.

Endpoints in W20ScalarT240.StationaryNineTail: stationary_nine_tail_impossible and stationary_nine_tail_dual_impossible. Cases are sourceL1/H0,targetH0 and sourceL0/H1,targetH1. Target depth is d, versus d-1 for the moving edge.

Intended pending consumer: actual53 third6/fourth12 source52=[13,17,11,13,17] forces source50 take5=[0,17,16,18,9], L50(5)=1,H50(5)=0,H51(5)=0. The separately owned actual-history proof can apply this obstruction. No forward lower bound, cap-existence claim, census or P196 decision.

Independent review0ecc6ada checked source98fb57ee. Current source0364ed03 differs only by correcting the header helper count from six to seven; mathematical declarations are byte-identical.
