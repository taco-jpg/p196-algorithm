# PaperExtremeRoots

**LEAN-VERIFIED.** Completes E2ExtremeUniformIsolation's physical-root unreachability proof for every base `b >= 2`, every positive temporal period, every binary overflow stream, and every positive spatial width.
The original `TStep` schoolbook transitions force any predecessor of the lower or upper uniform cut to be that same cut, using the existing all-base extreme-isolation theorem.
Backward propagation excludes the upper cut from the canonical root; the positive first coefficient excludes the lower cut, including the all-zero overflow stream.
Carry bounds and the exact trace bridge are proved from actual transitions; mismatch flags and non-overflow delayed digits are unrestricted.
Scope: literal physical position-automaton prefixes with temporal coefficient closure; no width, period, or radix cap.
No separate decimal uniform-cycle census, nonuniform SCC classification, ordinary-integer realization theorem, or decimal Lychrel existence is claimed.
Lean: `lean/P196/Obstructions/UniformTargets/ExtremeRoots/` (3 modules, 11 registered endpoints).
Registry: `lean/registry.d/obstructions/uniform-targets/extreme-roots/ExtremeRoots.json`.
Source and proof map: `reports/obstructions/periodic-bulk/extreme-cuts-unreachable-from-root.md`.
