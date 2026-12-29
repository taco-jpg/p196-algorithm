# Cofinal terminal rank obstruction to finite source-prefix exceptions

**CHECKED final concrete theorem.** See verification-final-summary.log and verified-status.json.
Prior UNVERIFIED draft 87b54f6e8642ed7150c02fe5f3392b751dc91390,
which preserved initial source/data hashes and checked subset.
Parent checked source-edge/last-edge/generic calculus checkpoints:
4a2be99f66bfacda16761b6a2bd7eb972e5cff94,
236dbf1d1b0c106a50d2482ea1104774155382bd. These are not counted again.

## Main checked theorem

For arbitrary K and original DFA M : DFA K, finite cutoff B, and
the terminal-language dependence condition TailLanguageRefines compact M B,
the original sparse repair checker is false. The condition says that
for words of pair-length at least B, membership depends only on the
original compact223 projected state and exact terminal center. In
particular, this excludes all finitely many word/prefix-exception
modifications to ANY terminal relabel of compact223, including expired
source-prefix trie clones and even decorated implementations that
retain additional private state but whose terminal language outside
finite lengths is projection-dependent. It does NOT exclude persistent
prefix memories, general ordered observers, or arbitrary original DFAs.

This is uniform in cutoff and refined state budget, not a fixed-state
lower bound. No positive original DFA or conjecture proof.

## Why cofinal links are essential

Ordinary finite terminal-conflict witnesses can be isolated by cloning
their exact short prefixes. A cofinal link is different: for EVERY B,
there is an original physical Link whose *both* pair lists have length
at least B and the same prescribed compact input/output terminal
cells. Such links force closure between eventual terminal labels
regardless of any finite exceptions.

CofinalTrace/TailRefinement generic proofs (already checked parent)
use exact original native stepRows/finishRows and their Walk soundness;
the marked-predecessor induction constructs arbitrary-length traces
from reachable marked nodes. No inference from SCC search completeness.
A rank r on selected terminal cells discharges each eventual accepted
cell by a cofinal Link to strictly lower rank or an originally forbidden
terminal label (Safe(image M) means M subset learner54=compact language).

## Sparse concrete certificate

Scalar discovery found 3257 joint nodes, 3202 graph-cofinal nodes.
The exact proof need NOT check that complete graph: it selects
527 reachable nodes with earlier checked parents, 511 marked nodes
with marked predecessors (no cycle length bound), and 434 selected
terminal nodes that serve 1880 rank-descending witnesses. Every
checked witness uses the original exact native row and terminal extra
transition. Rank limit = 4 (ranks 0..3); 2416 terminal cells assigned
rank below limit, with rank0 forbidden by base allowed labels.
No global edge-set enumeration/exhaustion is invoked.

All cells except the small exceptional state set {0,1,2,4,7,11}
have rank below limit; valid nonempty physical source words of at
least two coefficients cannot reach exceptional states. The checked
actual original orbit has arbitrarily long folded pair lists (strict
rank growth, bounded-width value bound), legal coefficients and center,
positive first coefficient, and is always accepted under Closed/seed.
Thus arbitrarily long accepted actual word contradicts certified
cofinal rank descent once beyond arbitrary B.

## Implementation notes

CofinalNodeData and split node checks: sparse reachable and marked
predecessor check certificates. FastLookup and FastNodeData: exact
generic append-index lemma and kernel-checked flatten equality to
original audited large arrays, preserving prior proof identities while
avoiding slow repeated large table accesses. Rank data/witness tables
use 16-entry blocks directly (unbuilt original rank data replaced before
verification). Rank check modules independently import only data to
limit memory; final aggregate imports exact proof chunks. PrefixCloneObstruction
contains final language/state/explicit finite-overlay corollaries.

Preliminary strict source/replay timeouts and killed process preserved
as unverified attempts, not mathematical evidence. Final proof
receipts identify exact source/object hashes and fresh imported
axiom audit bundle. No refs changed.

## Verification outcome

All 35 exact modules compiled strictly and replayed independently with
original Lean 4.19.0 and official lean4checker; 120 explicitly imported
and axiom-audited endpoints. The two generic parent modules account for
13 already credited endpoints; 107 new endpoints. Final fresh imported
audit bundle covers 24 modules/82 endpoints, previous exact per-module
audits cover the rest. All final checks exit 0, permitted axioms only.
See verification-final-summary.log, verified-status.json, AuditCofinalBundle.lean,
exact source and raw partial/final logs for provenance.
