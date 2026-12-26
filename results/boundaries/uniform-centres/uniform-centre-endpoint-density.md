# Exact density interval for literal uniform-center cycles
**LEAN-VERIFIED.** For every literal `PaperCentreEndpoints.Cycle K p s`, `K>=1`, actual period growth `G` satisfies `2G<=p<=4G`.
For initial center digit `3` or `6`, the complete ordinary proof strengthens this to `2G<p<4G`, with `2(G+1)<=p` and `p+2<=4G`.
No endpoint-width cap, temporal-period cap, assumed carry clock, or additional safety hypothesis is supplied.
The half-growth argument connects the existing physical `6/12` strip obstruction to the exact endpoint graph.
The quarter-growth argument formalizes PRO-R02-d-ce3c's four-state inverse invariant and derives its actual canonical root/center connection.
Both center phases, temporal rotations, arbitrary repetitions, and the final temporal coefficient seam are included.
Existing mathematical obstructions are credited; the contribution is their new Lean formalization/connection to this literal ordinary model.
No decimal witness, all-time palindrome-free orbit, or conclusion about `196` is claimed; the six-phase center is outside the strict theorem.
Lean: `lean/P196/Periodic/Centres/CentreEndpointDensity/`; registry: `lean/registry.d/periodic/centres/centre-endpoint-density/CentreEndpointDensity.json`.
Proof, source attribution, and scope: `reports/boundaries/uniform-centres/uniform-centre-endpoint-density.md`.
