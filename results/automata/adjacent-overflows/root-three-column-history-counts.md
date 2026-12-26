# Adjacent-ones canonical roots and three-column histories: exact counts
**LEAN-VERIFIED.** Converts the root-count claim in [Agent12AdjacentOnesFamilyNoGo.md](../../../reports/obstructions/overflow-schedules/repeated-adjacent-overflows-exterior-exclusion.md) section 2 and the all-repetition theorem in [Agent12ThreeColumnAllK.md](../../../reports/obstructions/overflow-schedules/repeated-11000-three-column-rigidity.md).
For every `r,k>=1`, the time-rooted decimal schedule `(11 0^r)^k` has exactly `2^k` closed canonical-root carry histories when `r=3`, and zero otherwise.
For every `k>=1`, `(11000)^k` has exactly `4^k` time-closed first-three-spatial-column histories, before any fourth-column requirement.
Every counted history retains all coefficients, chosen carries, and derived outgoing carry/digit ports in the original time interval.
Arbitrary raw histories yield actual `TStep` prefixes; the existing all-k rigidity theorem derives the coefficient blocks `(9,10,1,2,4)`, `(13,3,4,8,16)`, and `(15,10,4,8,17)`.
Complete temporal splitting and joining prove that the root has one free carry bit per block; for three columns, only the third-column carry word `(a,b,0,1,0)` remains free.
Injective and exhaustive encodings by `k` and `2*k` bits give complete duplicate-free enumeration lists of lengths `2^k` and `4^k`.
Every original source prefix packs to one counted history, preserving coefficients and carries; every counted history also has an original source realization with an exact packing round trip.
Extraction from the existing `TStep` model preserves its actual high carries; unused digits, mismatch flags, and out-of-range function values are not counted as extra histories.
Counts use the fixed time root, without quotienting by rotations; fourth/fifth-column trace formulas, SCC/census totals, and ordinary decimal-orbit claims are outside this package.
Lean: `lean/P196/Automata/RootLanguages/AdjacentCounts/`; registry: `lean/registry.d/automata/root-languages/adjacent-counts/AdjacentCounts.json`; detailed source mapping: `reports/automata/adjacent-ones/exact-history-counts-formalization.md`.
