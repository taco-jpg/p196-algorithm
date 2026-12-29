# MixedPeriod verification

The two coefficient sums in a MixedTime trajectory obey (x,y) ↦ (2x, 2y+4x) modulo nine. The joint residue pair returns after 18 steps, with no earlier return if x is prime to 3. The proof uses induction for arbitrary times and a kernel calculation on 81 residue pairs. It does not force a unit sum in any actual block. The direct dependency MixedTime is pinned at f62a7342c6ecdfdf2da7f12f8ca84feae997085d.

The [source](https://github.com/taco-jpg/p196-algorithm/blob/9d053184b14b84ad1e6d05513a5327ca7d72ba27/research/checkpoints/actual196-synchronized-cuts-590/drafts/01/MixedPeriod.lean.txt) is the exact file selected from the numbered drafts. The suffix .txt keeps this standalone checkpoint separate from active modules. The underlying library is fixed at [2243e27cd9](https://github.com/taco-jpg/p196-algorithm/commit/2243e27cd9d8ec477c9c900cb7fc1a2daecdb008). The [runner revision](https://github.com/taco-jpg/p196-algorithm/commit/553eac5b33737e6242f03002e1cfeaf44bb31762) and [job log](https://github.com/taco-jpg/p196-algorithm/actions/runs/52446173858/job/162240824442) identify the isolated serial execution. This receipt covers only MixedPeriod. Other modules in the same job are independent and some may have failed.

The runner compiled each dependency first. For this module it used the following commands, with the checker on its own build path. The final command re-imported the object and audited the declared endpoints.

    lean -j1 -DElab.async=false -o MixedPeriod.olean MixedPeriod.lean
    lean4checker MixedPeriod
    lean -j1 ImportedAudit.lean

Selected original log lines follow.

    2026-12-29T04:06:57.0120038Z   CHECKER_REF: e11f65c651edd58d68ba260015d2bfde5102cd7f
    2026-12-29T04:06:59.7775604Z Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
    2026-12-29T04:07:03.8424221Z   CHECKER_REF: e11f65c651edd58d68ba260015d2bfde5102cd7f
    2026-12-29T04:09:30.8885438Z INTAKE 9d053184b14b84ad1e6d05513a5327ca7d72ba27 research/checkpoints/actual196-synchronized-cuts-590/drafts/01/MixedPeriod.lean.txt MixedPeriod 5aeda4e603377363fd619eab7e6151f9ef4856c9
    2026-12-29T04:09:30.8886828Z SOURCE MixedPeriod 9e072b6e775a865b77e00b353c44b15154a08ca058af76bde7c5bdcece1a834b
    2026-12-29T04:09:32.0601780Z 'Fusion196.MixedTime.one_jump' depends on axioms: [propext, Quot.sound]
    2026-12-29T04:09:32.0602276Z 'Fusion196.MixedTime.many_jumps' depends on axioms: [propext, Quot.sound]
    2026-12-29T04:09:32.0603072Z 'Fusion196.MixedTime.modular_cycle' does not depend on any axioms
    2026-12-29T04:09:32.0603552Z 'Fusion196.MixedTime.joint_period' depends on axioms: [propext, Quot.sound]
    2026-12-29T04:09:32.0604008Z COMPILED MixedPeriod 70b4accdba58a7f9a37a2c94500bea1ce87a203084618ec341788e3b81635b27
    2026-12-29T04:10:59.2826387Z KERNEL MixedPeriod 0
    2026-12-29T04:11:16.1903330Z IMPORTED_AUDIT MixedPeriod 4 PASS
