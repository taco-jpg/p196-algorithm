# Repeated 101100 roots in every base and temporal phase
**LEAN-VERIFIED.** Converts [Agent16F2Repeated101100](../../../reports/nondecimal/rooted-exterior-schedules/repeated-overflow-101100-root-histories.md) and the mathematical claim of [Agent16F2Base4RootClassification](../../../reports/nondecimal/rooted-exterior-schedules/overflow-101100-root-classification.md).
For every base `b>=2`, repetition count `k>=1` and cyclic rotation of `(101100)^k`, the exact canonical-root first column has `4^k` closed carry histories when `b=4,5,6`, and zero otherwise.
Every local edge is the existing `MultiCounterJunction.TStep`, retaining its actual outgoing high carry.
The unbounded-base proof forces each six-step block's entrance to `floor((3b-3)/2)` and its exit into `4..7`, without assuming block closure or coefficient six-periodicity.
The surviving coefficient blocks are `(4,1,3,4,1,2)`, `(6,2,4,5,1,3)` and `(7,2,5,6,1,3)`; only carries at positions 0 and 3 are free.
Exact temporal splitting/gluing and an injective complete encoding by `2k` bits prove the duplicate-free count; rotation has a proved inverse on the full history data.
All source coefficient itineraries are proved six-periodic, including cyclic boundary crossing, at every temporal multiplier and rotation.
`carry_path_counted` preserves a prescribed actual carry word; `canonical_column_counted` and `counted_canonical_column` provide both original-source directions.
`canonical_column_exists_iff` gives existence exactly in bases 4,5,6; `primitive_root_count` supplies the earlier period-six four-history classification.
No higher spatial column, reachable SCC, center, ordinary integer orbit, Lychrel/196 conclusion, rotational quotient, or numerical-control census is claimed.
Lean: `lean/P196/Automata/RootLanguages/Repeated101100/`; registry: `lean/registry.d/automata/root-languages/repeated101100/Repeated101100.json`.
Coverage: [PaperRepeated101100Coverage.md](../../../reports/automata/carry-transducers/repeated-101100-canonical-root-coverage.md).
