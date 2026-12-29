# OrbitPeriods verification

Theorem `Fusion196.OrbitCuts.Periods.first_actual_deletion` applies to every k > 0. If a proper subsequence of the pair list of actual row n has the same endpoint as that row under every k-state DFA, then n + 7 ≥ 4(k − 1 + lcm(1,…,k)). Some letter occurs at least k − 1 times after the deletion and at least lcm(1,…,k) additional times before it. The hypothesis quantifies over all k-state machines. A collision in only one machine is insufficient.

The [source](https://github.com/taco-jpg/p196-algorithm/blob/b5146a1f21fbd2ffb96d13b13e01419a087ab85e/research/checkpoints/actual196-synchronized-cuts-590/drafts/01/OrbitPeriods.lean.txt) is the exact file selected from the numbered drafts. The suffix .txt keeps this standalone checkpoint separate from active modules. The underlying library is fixed at [2243e27cd9](https://github.com/taco-jpg/p196-algorithm/commit/2243e27cd9d8ec477c9c900cb7fc1a2daecdb008). The [runner revision](https://github.com/taco-jpg/p196-algorithm/commit/eacaacd0ae1931b993807346ed49991a0dac2f65) and [job log](https://github.com/taco-jpg/p196-algorithm/actions/runs/52445178543/job/162237612400) identify the isolated serial execution. This receipt covers only OrbitPeriods. Other modules in the same job are independent and some may have failed.

The runner compiled each dependency first. For this module it used the following commands, with the checker on its own build path. The final command re-imported the object and audited the declared endpoints.

    lean -j1 -DElab.async=false -o OrbitPeriods.olean OrbitPeriods.lean
    lean4checker OrbitPeriods
    lean -j1 ImportedAudit.lean

Selected original log lines follow.

    2026-12-29T03:59:28.2404878Z   CHECKER_REF: e11f65c651edd58d68ba260015d2bfde5102cd7f
    2026-12-29T03:59:31.6861310Z Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)
    2026-12-29T03:59:36.6494466Z   CHECKER_REF: e11f65c651edd58d68ba260015d2bfde5102cd7f
    2026-12-29T04:02:29.2185027Z INTAKE b5146a1f21fbd2ffb96d13b13e01419a087ab85e research/checkpoints/actual196-synchronized-cuts-590/drafts/01/OrbitPeriods.lean.txt OrbitPeriods c5d53dc3bd24bef971ccf702325af3f75ec62c4c
    2026-12-29T04:02:29.2186939Z SOURCE OrbitPeriods 545d81d3f9e52d547c85bc8af940e7cb6b93eebbf7bd1a25930f455d71508522
    2026-12-29T04:02:30.3500134Z 'Fusion196.OrbitCuts.Periods.congruent' depends on axioms: [propext, Quot.sound]
    2026-12-29T04:02:30.3500928Z 'Fusion196.OrbitCuts.Periods.strictly_more' depends on axioms: [propext, Classical.choice, Quot.sound]
    2026-12-29T04:02:30.3501971Z 'Fusion196.OrbitCuts.Periods.proper_deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
    2026-12-29T04:02:30.3502682Z 'Fusion196.OrbitCuts.Periods.first_actual_deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
    2026-12-29T04:02:30.3505832Z COMPILED OrbitPeriods 9958983ce34376dccf4b6f128bf020b96ada902484ea531c4df1e747d1c7df12
    2026-12-29T04:04:03.5786141Z KERNEL OrbitPeriods 0
    2026-12-29T04:04:20.5469715Z IMPORTED_AUDIT OrbitPeriods 4 PASS
