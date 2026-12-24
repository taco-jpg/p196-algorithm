# ExtremeUniformIsolation10
LEAN-VERIFIED (base 10, every overflow word): the uniform cut-automaton targets (0,0,0) and (1,1,9) have exactly one closed
predecessor trajectory, the constant one. Lean formalisation of the base-10 instance of `results/obstructions/absorbing-lattices/all-base-extreme-uniform-isolation.md`
(paper proof for every base; independently brute-forced for b<=5 and b=10 at small p in the audit).
Files: `lean/P196/Obstructions/UniformTargets/ExtremeUniformIsolation10/Main.lean`, fragment `lean/registry.d/obstructions/uniform-targets/extreme-uniform-isolation10/ExtremeUniformIsolation10.json`.
Not claimed: reachability from the root, other bases, non-uniform lattices, a Lychrel number.
