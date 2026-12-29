# OrbitBands verification

Theorem `Fusion196.OrbitCuts.single_cut` chooses a single nonempty block in an actual row once 8(a + 40N + b) ≤ n + 11, a ≥ 1. If the original certificate exists, there is a sequence of left contexts, blocks and right contexts. Row zero with one copy is the actual folded 196 row. For all d, k, the physical update maps k+2 copies at d to k copies at d+1. All copies are accepted. The repeated block keeps the same positive length. Its sum doubles modulo 9, giving a period of six, of least length six when the sum is coprime to 3. The two surrounding words grow, so this does not assert a periodic decimal orbit.

The [source](https://github.com/taco-jpg/p196-algorithm/blob/1e8d3ff19d3127b84a592f95b0cf686e465d9aa9/research/checkpoints/actual196-synchronized-cuts-590/drafts/03/OrbitBands.lean.txt) is the exact file selected from the numbered drafts. The suffix .txt keeps this standalone checkpoint separate from active modules. The underlying library is fixed at [2243e27cd9](https://github.com/taco-jpg/p196-algorithm/commit/2243e27cd9d8ec477c9c900cb7fc1a2daecdb008). The [runner revision](https://github.com/taco-jpg/p196-algorithm/commit/eacaacd0ae1931b993807346ed49991a0dac2f65) and [job log](https://github.com/taco-jpg/p196-algorithm/actions/runs/52445178543/job/162237612400) identify the isolated serial execution. This receipt covers only OrbitBands. Other modules in the same job are independent and some may have failed.

The runner compiled each dependency first. For this module it used the following commands, with the checker on its own build path. The final command re-imported the object and audited the declared endpoints.

    lean -j1 -DElab.async=false -o OrbitBands.olean OrbitBands.lean
    lean4checker OrbitBands
    lean -j1 ImportedAudit.lean

Selected original log lines follow.

    2026-12-29T03:59:28.2404878Z   CHECKER_REF: e11f65c651edd58d68ba260015d2bfde5102cd7f
    2026-12-29T03:59:31.6861310Z Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
    2026-12-29T03:59:36.6494466Z   CHECKER_REF: e11f65c651edd58d68ba260015d2bfde5102cd7f
    2026-12-29T04:02:25.9270348Z INTAKE 1e8d3ff19d3127b84a592f95b0cf686e465d9aa9 research/checkpoints/actual196-synchronized-cuts-590/drafts/03/OrbitBands.lean.txt OrbitBands fa9a902d68daa0c5d2238c901515a5c11645cb29
    2026-12-29T04:02:25.9272101Z SOURCE OrbitBands 3cf3e12933468726e5f1a4957fc0d336f40d6b6715ab91f5bb2a0e6baf22da6e
    2026-12-29T04:02:29.0927964Z 'Fusion196.OrbitCuts.cycle_budget' depends on axioms: [propext, Quot.sound]
    2026-12-29T04:02:29.0928525Z 'Fusion196.OrbitCuts.accumulated' depends on axioms: [propext, Quot.sound]
    2026-12-29T04:02:29.0929038Z 'Fusion196.OrbitCuts.exact_six' depends on axioms: [propext, Quot.sound]
    2026-12-29T04:02:29.0929513Z 'Fusion196.OrbitCuts.six_residues' depends on axioms: [propext, Quot.sound]
    2026-12-29T04:02:29.0930054Z 'Fusion196.OrbitCuts.three_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
    2026-12-29T04:02:29.0930635Z 'Fusion196.OrbitCuts.three_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
    2026-12-29T04:02:29.0931224Z 'Fusion196.OrbitCuts.unfold_band' depends on axioms: [propext, Classical.choice, Quot.sound]
    2026-12-29T04:02:29.0931808Z 'Fusion196.OrbitCuts.dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]
    2026-12-29T04:02:29.0932383Z 'Fusion196.OrbitCuts.single_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
    2026-12-29T04:02:29.0941116Z COMPILED OrbitBands 4f1e30ace77097609178d907cd4a06eca4f4fff8db89dede6b177f75f19573b2
    2026-12-29T04:04:03.0126936Z KERNEL OrbitBands 0
    2026-12-29T04:04:20.2879299Z IMPORTED_AUDIT OrbitBands 9 PASS
