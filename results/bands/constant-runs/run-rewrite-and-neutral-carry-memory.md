# Exact run rewrite and ordinary neutral carry memory
**Label: LEAN-VERIFIED**
Source: `reports/boundaries/multiband/interfaces-finite-states-and-run-growth-paper.md`, Theorems D1 and D2, including every explicit interface case.
Every bounded symmetric decimal coefficient word, in any positive run decomposition, has the exact stated full successor rewrite.
Both directional carry states and the final overflow come from the existing actual normalizer; no itinerary is assumed.
The formulas include neutral runs, singleton runs, every between-run bond, both overflow endpoints, and exact output width.
`ordinary_run_rewrite` derives all bounds and symmetry from an actual ordinary canonical pair word.
For every positive `n,m,r`, both carry-memory words have zero overflow and their neutral runs output respectively `9^m` and `18^m`.
Explicit positive canonical ordinary integer realizations and complete successor words are proved for every width, including odd centers.
For every radius, equal-width ordinary inputs have identical local windows at the same index but different next coefficients.
No bounded-radius rule exists even if it also receives the full width and absolute index.
Scope: D1–D2 only; D3–D7 isolated-interface dynamics, finite-template certificates, and decimal Lychrel existence are separate.
Lean: `lean/P196/DigitCarry/RunDynamics/RunRewrite/` (8 modules, 33 endpoints); registry: `lean/registry.d/digit-carry/run-dynamics/run-rewrite/RunRewrite.json`.
Details: `reports/bands/constant-runs/run-rewrite-and-neutral-carry-memory.md`.
