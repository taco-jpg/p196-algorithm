# Complete uniform decimal bulk cycles

**LEAN-VERIFIED.** REPORT_204 Theorem 3 and the overlapping uniform part of REPORT_214.
The exact carry equations derive doubling below nine, doubling minus eighteen above nine, and outputs zero/nine/eighteen at nine.
Every nonempty closed uniform bulk path belongs to exactly one of `[0]`, `[18]`, `[6,12]`, `[2,4,8,16,14,10]`, `[9]`.
The corresponding minimal periods are 1, 1, 2, 6 and 1; a closed path exists exactly at multiples of its period.
All statements use the existing actual `PaperTwoCell.Step` and `Path` relations, for arbitrary clock lists of either overflow alignment.
Every displayed cycle edge is realized by actual cyclic bit carries, including the neutral-nine decoration.
These are bulk statements; finite embeddings, moving interfaces and ordinary nonpalindromic infinite orbits are not asserted.
Together with PaperTwoCell, this closes both uniform and nonuniform decimal two-cell temporal-cycle classifications.
Lean: `lean/P196/Periodic/Bulk/UniformCycles/`; registry: `lean/registry.d/periodic/bulk/uniform-cycles/UniformCycles.json`.
