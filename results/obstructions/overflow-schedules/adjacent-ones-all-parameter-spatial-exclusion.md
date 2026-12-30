# Adjacent-ones families: all-run-length, all-repetition spatial exclusion
**LEAN-VERIFIED.** Converts the exclusion in [Agent12AdjacentOnesFamilyNoGo.md](../../../reports/obstructions/overflow-schedules/repeated-adjacent-overflows-exterior-exclusion.md) and the all-k obstruction in [Agent12SixthColumnNoGoAllK.md](../../../reports/obstructions/overflow-schedules/repeated-11000-sixth-column-obstruction.md).
For every `r>=1`, `k>=1`, the exact time-rooted position automaton for `(11 0^r)^k` has spatial depth at most five and no reachable directed cycle.
An actual closed canonical-root column first forces `r=3`, using the existing `RootStep` relation and lower/upper binary-growth bounds.
For `(11000)^k`, arbitrary actual `TStep` prefixes force the three coefficient blocks in [Agent12ThreeColumnAllK.md](../../../reports/obstructions/overflow-schedules/repeated-11000-three-column-rigidity.md), for every block and every `k`.
A sound and complete five-time enumerator retains every chosen carry, coefficient, and outgoing port; no transfer table or SCC classification is assumed.
Kernel-checked rank certificates for the complete fourth/fifth transfer force all closed boundary pairs into `{(9,9),(15,0),(15,9)}`.
The complete compatible sixth transfer forces each block's fourth boundary coefficient from `15` to `9`, contradicting closure for every positive `k`.
The source's unrecorded nonoverflow partner digits and the transducer mismatch flags are both restored internally, preserving coefficients and carry choices.
Generic directed-walk concatenation and pumping turn the missing six-column prefix into the all-spatial-width reachable-cycle exclusion.
Companion coverage: [PaperAdjacentCounts](../../digit-carry/adjacent-statistics/adjacent-ones-root-and-three-column-counts.md) proves the root/three-column counts; [PaperAdjacentTransferCounts](../../digit-carry/adjacent-statistics/adjacent-ones-four-and-five-column-transfer-counts.md) proves the four/five-column formulas. Separate finite census totals and SCC multiplicities remain outside these statements.
No claim concerns other time origins, other overflow words, a decimal Lychrel number, or the orbit of 196.
Lean: `lean/P196/AdjacentDigitStatistics/AdjacentOnes/`; registry: `lean/registry.d/PaperAdjacentOnes.json`; detailed source coverage: `reports/obstructions/overflow-schedules/adjacent-ones-all-parameter-spatial-exclusion.md`.
