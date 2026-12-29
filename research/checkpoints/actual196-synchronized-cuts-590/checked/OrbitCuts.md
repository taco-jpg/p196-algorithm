# OrbitCuts verification

Theorem `Fusion196.OrbitCuts.synchronized` finds two spatial cuts on an actual 196 row at any time n with 8(a + N·40^h + b) ≤ n + 11 and a ≥ 1. The two cuts have the same DFA state initially and the same physical transducer state on each of the h rows. For every repetition count, including zero, they give legal folded decimal transitions through those h steps. Under the original Closed, Safe and seed premises all those rows are accepted and the source rows avoid BadWord. The cuts may depend on h. This necessary condition does not decide existence of a finite certificate.

The [source](https://github.com/taco-jpg/p196-algorithm/blob/2de285f8b34e8f51973e40a4fb413507fad101e0/research/checkpoints/actual196-synchronized-cuts-590/drafts/02/OrbitCuts.lean.txt) is the exact file selected from the numbered drafts. The suffix .txt keeps this standalone checkpoint separate from active modules. The underlying library is fixed at [2243e27cd9](https://github.com/taco-jpg/p196-algorithm/commit/2243e27cd9d8ec477c9c900cb7fc1a2daecdb008). The [runner revision](https://github.com/taco-jpg/p196-algorithm/commit/78078a9ad65e884b3dba558498ce7f099fd4e687) and [job log](https://github.com/taco-jpg/p196-algorithm/actions/runs/52444550067/job/162235544327) identify the isolated serial execution. This receipt covers only OrbitCuts. Other modules in the same job are independent and some may have failed.

The runner compiled each dependency first. For this module it used the following commands, with the checker on its own build path. The final command re-imported the object and audited the declared endpoints.

    lean -j1 -DElab.async=false -o OrbitCuts.olean OrbitCuts.lean
    lean4checker OrbitCuts
    lean -j1 ImportedAudit.lean

Selected original log lines follow.

    2026-12-29T03:54:25.1223639Z   CHECKER_REF: e11f65c651edd58d68ba260015d2bfde5102cd7f
    2026-12-29T03:54:27.9522721Z Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
    2026-12-29T03:54:31.5728388Z   CHECKER_REF: e11f65c651edd58d68ba260015d2bfde5102cd7f
    2026-12-29T03:56:10.4751191Z INTAKE 2de285f8b34e8f51973e40a4fb413507fad101e0 research/checkpoints/actual196-synchronized-cuts-590/drafts/02/OrbitCuts.lean.txt OrbitCuts fcd5a80767de23cbb6c0af0ffe80cfa097e28546
    2026-12-29T03:56:10.6078250Z SOURCE P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClosedPaths 1de6ad7e6e44d27f60cdd851d76d177d1db996c9c71e268ff16fb3383cc0161c
    2026-12-29T03:56:10.8226911Z 'Agent104.DFASafety.NativeEncodingCompleteness.closed_accepting_path' depends on axioms: [propext, Quot.sound]
    2026-12-29T03:56:10.8227715Z 'Agent104.DFASafety.NativeEncodingCompleteness.closed_iff_accepting_paths' depends on axioms: [propext, Quot.sound]
    2026-12-29T03:56:10.8228775Z COMPILED P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClosedPaths 00909fad511595a063fc5d93262991e9738e22ab194b47b91b48e7f95640bb0b
    2026-12-29T03:56:10.8229454Z SOURCE OrbitCuts 5751443546f6a56bd790c8f0800ed9f32d39c36aa979c7c2935a928fd3d5a177
    2026-12-29T03:56:12.9675215Z 'Fusion196.OrbitCuts.physical' depends on axioms: [propext, Quot.sound]
    2026-12-29T03:56:12.9675555Z 'Fusion196.OrbitCuts.long' depends on axioms: [propext, Quot.sound]
    2026-12-29T03:56:12.9676208Z 'Fusion196.OrbitCuts.splice_step' depends on axioms: [propext, Classical.choice, Quot.sound]
    2026-12-29T03:56:12.9676542Z 'Fusion196.OrbitCuts.find_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
    2026-12-29T03:56:12.9676878Z 'Fusion196.OrbitCuts.synchronized' depends on axioms: [propext, Classical.choice, Quot.sound]
    2026-12-29T03:56:12.9681963Z COMPILED OrbitCuts 5f848f91b06cb65ef85d7ac8b827cedf99b697598ad7fed2fd7e32b82aa46133
    2026-12-29T03:57:12.8137880Z KERNEL OrbitCuts 0
    2026-12-29T03:57:21.5460053Z IMPORTED_AUDIT OrbitCuts 5 PASS
