# Actual-orbit first-hit and terminal-cap refinements

Selected actual-history refinements, ancestor/downstream cases, nongrowth prefixes and tenth-coordinate cap restrictions around the first-hit framework.

## Scope and status

Original Native127/128 verification applies only to the exact original module and its fully audited type. Width, complete frame, incoming carry, actual-history and branch hypotheses remain necessary. Finite scalar counterexamples do not supply actual-orbit witnesses.

This guide covers a fixed publication interval and preserves the exact original bodies. [Source-specific status](../../../docs/history/intakes/d249-to-cb552/STATUS.md) separates original compiler, object replay, type/axiom, failed, unentered, computational and paper-proof evidence. No new theorem verification is supplied by the migration.

## Subject navigation

| Topic | Distinct contents | New physical copies | Representative source or evidence |
|---|---:|---:|---|
| e-three/seventeen-exclusion | 23 | 22 | [Open retained material](source-history/through-946e096/cp209/d56d51f168b2c38f/CapAllSeventeen_source.lean) |
| high-tenth-counterexamples | 1 | 1 | [Open retained material](high-tenth-counterexamples/source-history/high-tenth-review-counterexamples--81b4bcd0e59e.lean) |
| nongrowth-prefix/first-c | 35 | 33 | [Open retained material](source-history/through-d249659/cp216/8dea3395c8e16c35/Actual196ElevenSixOneLowFourthObstruction.lean) |
| nongrowth-prefix/low-first-bit | 10 | 9 | [Open retained material](source-history/through-d249659/cp216/ec856de8e36088bd/Actual196EighteenFourFiveFourObstruction.lean) |
| nongrowth-prefix/second-c | 21 | 20 | [Open retained material](source-history/through-d249659/cp216/471df8599fa544c6/Actual196NineThirteenNineZeroSixthSurvivor.lean) |
| nongrowth-prefix/second-growing-bit | 18 | 17 | [Open retained material](source-history/through-d249659/cp214/f6f114091ca2d92c/Actual196EighteenFourThirteenGrowingRefinement.lean) |
| nongrowth-prefix/sixth-growing | 8 | 8 | [Open retained material](nongrowth-prefix/sixth-growing/custody-records/result.json-record--0fd3263fbb27.json) |
| ten-eighteen/downstream | 24 | 23 | [Open retained material](source-history/through-946e096/current-active-originals/ec16d28addafcc7c/Actual196FirstGrowingFifteenEThreeTenEighteenDownstream.lean) |
| ten-eighteen/high-eighth | 9 | 9 | [Open retained material](ten-eighteen/high-eighth/custody-records/result.json-record--0b5de0f85cc6.json) |
| ten-eighteen/high-tenth | 20 | 20 | [Open retained material](ten-eighteen/high-tenth/audits/actual196-first-growing-fifteen-ethree-ten-eighteen-high-tenth-imported-audit--4eb047b96f9d.lean) |
| ten-eighteen/high-tenth-counterexamples | 20 | 20 | [Open retained material](ten-eighteen/high-tenth-counterexamples/audits/high-tenth-review-counterexamples-imported-audit--cf5774c634d8.lean) |
| ten-eighteen/low-four-nine-tenth | 21 | 21 | [Open retained material](ten-eighteen/low-four-nine-tenth/source-history/actual196-first-growing-fifteen-ethree-ten-eighteen-low-four-nine-tenth--ff7c3a84eb08.lean) |
| ten-eighteen/low-successor-tenth | 24 | 24 | [Open retained material](ten-eighteen/low-successor-tenth/source-history/actual196-first-growing-fifteen-ethree-ten-eighteen-low-successor-tenth--f97aa1380aac.lean) |
| ten-eighteen/low-two-tenth | 20 | 20 | [Open retained material](ten-eighteen/low-two-tenth/audits/actual196-first-growing-fifteen-ethree-ten-eighteen-low-two-tenth-imported-audit--e2c1df5685b0.lean) |
| ten-eighteen/original-next | 24 | 23 | [Open retained material](source-history/through-d249659/cp210/e298ba79ef3cacad/RootTenEighteenOriginalNextSource.lean) |
| ten-eighteen/tenth | 23 | 22 | [Open retained material](source-history/through-946e096/cp207/b5da90717ff90915/RootTenEighteenTenthSource.lean) |
| ten-ten/ancestor | 25 | 24 | [Open retained material](source-history/through-d249659/cp216/5344ec70fc8ddb6e/Actual196FirstGrowingFifteenEThreeTenTenAncestor.lean) |
| ten-ten/seventeen-exclusion | 25 | 24 | [Open retained material](source-history/through-946e096/cp206/70b47d41a84edcf4/dependent_source.lean) |
| ten-ten/zero-zero-exclusion | 25 | 24 | [Open retained material](source-history/through-946e096/current-active-originals/37af500563ded0eb/Actual196FirstGrowingFifteenEThreeTenTenZeroZeroExcluded.lean) |
| terminal-cap-refinements | 177 | 174 | [Open retained material](terminal-cap-refinements/source-history/actual196-one-growth-first-hit-seventeen-original-c2-bone-growing-high-return--05b6b8683b37.lean) |
| twelve-five/downstream | 14 | 13 | [Open retained material](source-history/through-d249659/hosted126/2833e69a2be3f6cb/Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling.lean) |
| twelve-five/eleventh | 67 | 64 | [Open retained material](source-history/through-d249659/cp216/059823f6a4e7c25a/Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling.lean) |
| twelve-five/original-next | 16 | 16 | [Open retained material](twelve-five/original-next/source-history/actual196-first-growing-fifteen-ethree-twelve-five-original-next-scalar--559c1d12f733.lean) |
| verification-cohort-127 | 21 | 10 | [Open retained material](verification-cohort-127/source-history/actual196-first-growing-fifteen-ethree-twelve-five-original-next-original--0a43e9489554.lean) |
| verification-cohort-128 | 4 | 4 | [Open retained material](verification-cohort-128/controls/activate--2c1aad551db2.json) |
| verification-cohort-129 | 9 | 9 | [Open retained material](verification-cohort-129/source-history/actual196-two-eight-seven-two-three-eleven-obstruction--7e175a52b9aa.lean) |
| verification-history/cohort-127 | 56 | 35 | [Open retained material](../nongrowth-windows/source-history/orbit-bands-and-carry-histories/first-hit/seventeen/verification/frozen-original/hosted075/original/records/record-0018.json) |
| verification-history/cohort-128 | 17 | 17 | [Open retained material](verification-history/cohort-128/custody-records/materialization.json-record--133ecf5aa9ab.json) |

The complete old-path/version correspondence is in the [original-path resolver](../../../reproduction/original-snapshots/d249-to-cb552/README.md). Identical byte aliases preserve authorship and every original occurrence; they do not assert mathematical equivalence. Original commands require their original isolated source context.

The authoritative remaining obligations are in [OPEN_PROBLEMS.md](../../../docs/OPEN_PROBLEMS.md). P196 remains unresolved.
