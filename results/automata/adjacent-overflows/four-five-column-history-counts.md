# Adjacent-ones four/five-column histories: exact all-repetition counts
**LEAN-VERIFIED.** Converts the main count, recurrent matrix, and characteristic-polynomial claims in [Agent12FourthColumnAllK.md](../../../reports/obstructions/overflow-schedules/repeated-11000-fourth-column-transfer.md) and [Agent12FifthColumnAllK.md](../../../reports/obstructions/overflow-schedules/repeated-11000-fifth-column-obstruction.md).
For every `k>=1`, the fixed time-rooted decimal schedule `(11000)^k` has exactly `4^k+T_k` closed first-four-spatial-column histories, where `T_0=2`, `T_1=8`, and `T_(n+2)=8*T_(n+1)+24*T_n`.
This is the paper's integer form of the fourth-column count; a separate theorem over real square roots is not registered.
The exact first-five-column count is zero for odd `k`, and `2*6^(k/2)` for even positive `k`.
The complete recurrent edge lists retain 80 and 8 distinct actual local carry realizations and derive every entry of the displayed eight-state and three-state weighted matrices.
Exhaustive rank certificates force all closed histories into those state sets; literal temporal splitting, gluing, and head/tail recovery prove an injective and exhaustive history-to-walk correspondence.
Complete duplicate-free enumerations have lengths `trace(M^k)`; checked one-step matrix products and induction establish the integer formulas for unbounded `k`.
The characteristic determinants are defined by Laplace expansion and proved to be `x^5*(x-4)*(x^2-8*x-24)` and `x*(x^2-6)` using bounded kernel-checked minors.
Original source prefixes and existing `TStep` prefixes pack to counted histories; every counted history has a source realization with an exact packing round trip.
Five-column source and `TStep` prefixes exist exactly for even positive `k`; coefficients, carries, and derived ports retain their original time labels.
Full transient census/SCC/necklace totals, other-base numerical controls, rotations, and ordinary decimal-orbit claims are outside this package's scope.
Lean: `lean/P196/Automata/RootLanguages/AdjacentTransferCounts/`; registry: `lean/registry.d/automata/root-languages/adjacent-transfer-counts/AdjacentTransferCounts.json`; detailed coverage: `reports/automata/adjacent-ones/fourth-fifth-column-transfer-counts.md`.
