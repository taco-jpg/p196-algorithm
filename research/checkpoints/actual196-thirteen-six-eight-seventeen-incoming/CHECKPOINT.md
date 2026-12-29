# Actual thirteen-six remaining incoming chain

Status: SOURCE_ONLY_UNCOMPILED. Original P196 remains UNDECIDED.

Module: P196.Actual196NongrowthAdjacency.ThirteenSixEightSeventeenIncoming.

For a supplied canonical actual196 row of width W>=5, the three public endpoints propose:

1. actual196_three_six_eleven_growing_incoming: [3,6,11] has the SAME actual growing predecessor [12,3+9*a,8+9*b], width L=W-1>=5. Every clock, canonical/admissible witness, complete pointwise nextColumns join, low/high carries and fourth interval 8-b+c..17-b+c are retained. L=5 forces b=0,c=a,current fourth=11; L=6 forces c=b,current fourth=16.
2. actual196_six_thirteen_three_nongrowing_incoming: [6,13,3] has the SAME actual nongrowing predecessor [3,6,11], width W, retaining the complete join and both carry vectors.
3. actual196_thirteen_six_eight_seventeen_incoming: [13,6+9*r,8+9*s] with bits r,s forces r=0 and SAME actual nongrowing parent [6,13,3+5*s]. For s=0 the entire additional nongrowing [3,6,11] and growing [12,3+9*a,8+9*b] history is retained.

This continues Root95's already-announced remaining [13,6,8+9*s] direction, complementary to M193's [11,3,14] lane. These are necessary actual-orbit restrictions, not an all-time exclusion or a P196 verdict. The s=1 branch and larger-width source continuation remain open.

Direct accepted import: ThirteenSixFifteenLowSecond. Original unchanged source core e730fbadfdb6043b3af14e4277af5ce98b8b8056; native acceptance and same-object replay/audit at 414fd9405d1a007d02bf94b2442ed74330596514, prefix research/checkpoints/actual196-thirteen-six-fifteen-low-second-native. Its object SHA256 ee0718369d518a5d0fd77b16a2d0b656782e8d855195cb8dcdba6513282e7d72 (1305312 bytes) is restore-only. The original three-provider closure is reused literally. No accepted proof is rebuilt or replayed.

Proof argument: nongrowing [3,6] would have actual parent [1,13], excluded by the accepted actual outer-one second<=10 theorem. Growing [6,13,3] has delayed third residue >=6 and is impossible. A growing row cannot emit outer13 under the actual low carry. Nongrowing scalar inversions retain the exact shared parent; no independent prefix is substituted for an actual predecessor.

The source's four private common helpers are reused from the accepted module; all three full public types, expanded audit types and ordered argument lists are in TYPE_INVENTORY.json. Strict Lean4.19 compilation, official unchanged-object replay and the complete imported audit are pending for this exact source. No theorem is credited before those receipts exist.
