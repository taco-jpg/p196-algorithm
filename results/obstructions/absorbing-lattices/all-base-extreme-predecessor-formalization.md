# PaperExtremeIsolation
**LEAN-VERIFIED:** in every radix b >= 2 and every finite overflow word, the only closed carry trajectories into the extreme uniform targets 0 and 2b-2 are their canonical constant trajectories.
**LEAN-VERIFIED:** both trajectories exist; for nonempty temporal words, the initial coefficient is forced to the corresponding extreme.
**LEAN-VERIFIED:** the exposed-radix relation at b=10 is equivalent to the pre-existing `AuditE.walk` checker.
This extends the existing decimal-only proof rather than duplicating its finite lookup tables.
Source: unique-predecessor portion of `results/obstructions/absorbing-lattices/all-base-extreme-uniform-isolation.md`.
Code: `lean/P196/Obstructions/UniformTargets/ExtremeIsolation/Main.lean`; endpoints: `lean/registry.d/obstructions/uniform-targets/extreme-isolation/ExtremeIsolation.json`.
Physical-root unreachability, the decimal cycle census, nonuniform targets, and decimal Lychrel existence are outside this formalization.
