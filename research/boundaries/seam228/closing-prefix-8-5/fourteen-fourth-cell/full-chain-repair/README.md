# Source17 full-chain proof repair01

## Original result

The canonical candidate `434406cd23a26b31c72fdd70516e31fbe7291ecc`, run51992610500, job160754106174, failed during the declaration `fourteen_fourth_full_chain`. The primary diagnostic was a deterministic timeout at `whnf`, after reaching8,000,000 heartbeats, at the end of the declaration on line323. No finer failing tactic or memory cause is established.

The later unknown identifier and `sorryAx` audit output follow that failed declaration. The submitted source had no syntactic proof hole, but the run is not accepted. Official kernel-replay and endpoint-audit phases were not reached. The original job log was captured once by its owner. The artifact was not downloaded. [The sealed failure](canonical_failure.json) gives all immutable report, receipt, log and outcome identities.

## Distinct repair

[The original source](failed.lean.txt) and [repair01](repair01.lean.txt) preserve the same17 theorem statements,16 other proof bodies, two public endpoints, two axiom-audit commands, imports and options. Only the body of `fourteen_fourth_full_chain` changes.

Eight explicit edits replace final broad arithmetic search with direct reconstruction of the three alternatives; isolate quotient and upper-bound arithmetic from unrelated hypotheses; and use existing Nat lemmas for zero quotients and the phase49 linear equality. These changes are intended to reduce proof-search work. They do not establish the exact cause of the original timeout.

[The source packet](source_packet.json) contains both exact sources and each literal change. [The author comparison](author_comparison.json) records56 preservation checks, all passing once. Independent source review and a distinct canonical run are pending at this publication. This file is archived as text and is not an accepted active Lean module.

The mathematical contract remains a necessary condition on the actual original Q with independent Fin3 laps: the c14 fourth-source cases are (b4,reverse-carry,c4)=(4,1,9),(5,0,10),or(6,0,12). No realizability or global exclusion is asserted, and P196 remains unresolved.
