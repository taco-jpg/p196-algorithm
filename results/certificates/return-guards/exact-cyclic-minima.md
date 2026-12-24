# Componentwise least cyclic bounds and the original checker
**LEAN-VERIFIED.** Converts REPORT_208 section4.2, including sharpness and the correlated-domain obstruction.
For every positive period P and signed gain cycle with nonnegative total, the rotated maximum prefix deficits give the componentwise least feasible bounds.
When each gain is at least minus2, every bound is between2 and2P.
The abstract cycle of P-1 losses of2 followed by a gain of2(P-1) attains2P exactly, for every P>=1.
Actual repeated recurrences have the exact lap drift; negative total gain eventually violates the floor2 even in an arbitrary correlated two-coordinate domain.
Naturalization retains every least bound exactly, with its nonnegativity proved.
The original return-checker gains automatically satisfy the minus2 floor by their literal gamma/trim definitions.
The new least bounds are accepted by the unchanged original Boolean checker exactly when its structural equations hold and both totals are nonnegative.
Every other accepted bound choice dominates them componentwise; every new bound is at most2P.
No structural cycle, realizable sharp gain example, ordinary integer witness, or decimal Lychrel existence is supplied.
Lean: `lean/P196/Certificates/Returns/CyclicMinima/`; registry: `lean/registry.d/certificates/returns/cyclic-minima/CyclicMinima.json`.
Proof map: [PaperCyclicMinima.md](../../../reports/certificates/return-guards/exact-cyclic-minima.md).
