# Exact predecessor of the actual zero-gap entry

Status: COMPLETE LEAN SOURCE, UNCOMPILED. No accepted theorem or P196 verdict.

Source module: P196.Actual196NongrowthAdjacency.ZeroGapPredecessor.
Original source Git blob: 2c183764c564b3bb665fdd95bff0fe3f9ad9e8c8.
Source lives outside the active build until one coordinated canonical gate.

## Mathematical statement

For every admissible complete decimal pair word q of source width L, if its actual successor begins (10,9,0,0), then L >= 5, the same actual addition grows, and the source begins (9,9,10,9). Its forward carries at cuts 0..4 are 0,0,0,1,1; its backward carries at cuts L,L-1,L-2,L-3,L-4 are 1,1,1,0,0.

The canonical and positive-orbit consumers bind these conclusions to the exact caller-supplied predecessor integer. They do not choose an independently realizable word.

## Complete carry argument

The successor is symmetric. The original three-column prefix already forces target width at least5; width5 identifies positions1 and3 and would give9=0. Thus target width>=6 and source width>=5.

For nongrowth, the original even inverse at position0 gives q0=5 and both next outer carries zero. Output9 at position1 forces q1=4, low carry0, high incoming carry1. Output0 at position2 forces q2=10, low carry1, high incoming carry0. At position3, the high outgoing carry0 makes q3+b<10. Zero output requires q3+b=0, whereas the low digit is then1. Contradiction.

For growth, the original outer equation gives q0=9 and low carry0, while the terminal high carry forces the first backward carry1. The delayed high digit is0. Output9 forces q1=9, low carry0, next backward carry1; the next delayed digit is0. Output0 forces q2=10 and low carry1. The FOURTH output0 forces the delayed digit (the next backward carry) to0 and q3=9; the backward transition then forces the following carry0. The fourth low carry is1.

The source includes every original formula and all bounded carry conditions, using omega only for literal-base arithmetic. The width5 existing source55544 and target100099 are consistent and sharp. Its earlier predecessor47770 is already in PaperThreeRun; it is not recomputed or re-proved here.

## Direct connection

Researcher11's already accepted FourEntryPrefix.actual196_four_run_zero_gap obtains the SAME actual predecessor prefix10,9,0,0 from the four-nongrowth entry with postgrowth prefix1,0,10,0. The new result supplies one more forced growth in that exact preceding history. It is a necessary restriction on this subcase, not an exclusion of the entire branch.

## Verification and dependencies

No native execution yet. Independent mathematics review confirms the full carry argument and minimum-width case. Actual strict compilation, official SAME-object lean4checker replay, and imported endpoint axiom audits remain required.

Only PrefixObstruction is imported. It imports LychrelDigitSums, which imports Std. Exact accepted source/key pins are reused from researcher10's173c366decd023987eff043edee9c711c6d71723 dependency intake. No existing result, census, or accepted object was rerun.

Endpoints:
- zero_gap_width_ge_six
- no_nongrowth_zero_gap
- overflow_zero_gap_inverse
- zero_gap_inverse
- canonical_zero_gap_inverse
- numeric_zero_gap_predecessor
- orbit_zero_gap_predecessor

## Coordination

Serotine researcher90, task p196-four-nongrowth-zero-gap-preceding-growth-r90, fence1.
GitHub issue481 comment8044934876. Researcher11 and manager79 have been contacted for exact composition and overlap checks.
Existing10/18/89/94/95 mixed-prefix scopes remain separate.
