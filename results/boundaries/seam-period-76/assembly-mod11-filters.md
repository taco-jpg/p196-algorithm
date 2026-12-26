# Exact N76 assembly seam-charge filters

**LEAN-VERIFIED.** Full `MovingWall.mwedgeOK` acceptance for the specified rec0/U20/N76/V3 assembly implies 38 necessary seam residues modulo11.
The unknown local seam has width18; displacement is `floor(10*t/76)`; the exact adapter states and four trim counts are fixed.
The constrained seam phases are exactly `t%4=1` or `t%4=2` among the first76 phases.
All228 odd-center entries in the six-copy, 456-phase assembly agree on those38 residues.
Each case uses an even palindromic source center, one or two actual checked steps, and odd-target charge extraction with the full root retained.
Existing modulo11 laws and moving-wall soundness are imported.
No SAT/checker equivalence, accepted edge/cycle existence, infinite orbit, or decimal Lychrel witness is asserted.
Lean: `lean/P196/Boundaries/Seam76/AssemblyMod11/`; registry: `lean/registry.d/boundaries/seam76/assembly-mod11/N76AssemblyMod11.json`.
Table: `calculation/boundaries/period76/mod11-assembly/seam_residues.json`; report: `reports/boundaries/seam-period-76/assembly-mod11-filters.md`.
