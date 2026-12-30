# Exact reachable-cycle classification for repeated 101100
**LEAN-VERIFIED.** Converts the mathematical all-base/all-period claim of [Agent16F2RepeatedSecondNoGo](../../../reports/nondecimal/rooted-exterior-schedules/repeated-overflow-101100-spatial-cycle-classification.md) and the `k=1` cycle-classification claim of [Agent16F2FixedBase4AllBase](../../../reports/nondecimal/rooted-exterior-schedules/overflow-101100-reachable-scc-classification.md).
For every `b>=2`, `k>=1` and cyclic rotation of `(101100)^k`, the exact canonical-root position graph has a reachable positive spatial cycle if and only if `b=4`.
The graph uses the source's legal ports, complete bounded temporal coefficient/carry histories, closure, and strictly positive coefficient on every edge leaving the canonical root.
The frozen PaperRepeated101100 theorem supplies the actual all-base root restriction and derives its six-periodic coefficient table; no coefficient period is assumed here.
A complete paired-carry enumerator checks every second-column transition in bases 5 and 6 at all six phases, retaining both carry words and the whole second coefficient trace.
Kernel-checked strict ranks exclude a closed temporal history for every positive repetition count; every genuine two-column prefix therefore forces base four.
An explicit nine-edge base-four path reaches a constant-three self-loop; every edge is checked, then repeated and rotated symbolically for all `k` and phases.
`repeated_position_cycle_iff` is the full graph classification; `source_prefix_exists_iff` and `actual_prefix_exists_iff` classify every width at least two.
Both original-source and existing `MultiCounterJunction.TStep` prefix bridges preserve all coefficients and actual high carries, restoring only omitted digits and derived mismatch flags.
No minimum-depth theorem, complete reachable-graph/SCC census totals, ordinary integer realization, center, decimal Lychrel/196 conclusion, or control-run count is claimed.
Lean: `lean/P196/Automata/RootLanguages/Repeated101100Exterior/`; registry: `lean/registry.d/automata/root-languages/repeated101100-exterior/Repeated101100Exterior.json`.
Coverage: [PaperRepeated101100ExteriorCoverage.md](../../../reports/automata/carry-transducers/repeated-101100-exterior-coverage.md).
