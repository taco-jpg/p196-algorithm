# MixedProducts verification r2

The proof rules out every nonempty mixed return at three original 196 prefixes, with rejection horizons four, three and two updates. For each prefix a state-dependent policy that chooses a nonempty product at every state must send some two distinct reachable states to the same successor. The imported consumer audit passed all fourteen endpoints.

## Frozen inputs

- [Source a5402e433c11](https://github.com/taco-jpg/p196-algorithm/blob/a5402e433c1131288453cbeaead11c5d0016085a/research/checkpoints/folded-dfa-196-fusion/mixed-products-588/drafts/02/MixedProducts.lean.txt) with Git blob `4dd90464100e3ff0fb0fd2542f46762890b32749`
- Canonical imports from `2243e27cd9d8ec477c9c900cb7fc1a2daecdb008`
- [Serial CI](https://github.com/taco-jpg/p196-algorithm/actions/runs/52444550067/job/162235544327) at `78078a9ad65e884b3dba558498ce7f099fd4e687`
- Lean 4.19.0, x86-64 Linux, commit `6caaee842e94`
- [lean4checker e11f65c651ed](https://github.com/leanprover/lean4checker/tree/e11f65c651edd58d68ba260015d2bfde5102cd7f)

## Verification

The runner staged the source as `MixedProducts.lean` in the compiled provider directory. It used these commands with that directory on `LEAN_PATH` and the pinned checker on the executable path.

```sh
lean -j1 -DElab.async=false -o MixedProducts.olean MixedProducts.lean
lean4checker MixedProducts
```

The following lines are the module-specific log extract. The aggregate run includes other independent submissions. The record covers this module only.

```text
2026-12-29T03:56:22.8127692Z INTAKE a5402e433c1131288453cbeaead11c5d0016085a research/checkpoints/folded-dfa-196-fusion/mixed-products-588/drafts/02/MixedProducts.lean.txt MixedProducts 4dd90464100e3ff0fb0fd2542f46762890b32749
2026-12-29T03:56:28.2407108Z SOURCE MixedProducts 137d01000607181d2a32f211cd2b00d271049ebae9d8dd5c159de401c240ce20
2026-12-29T03:56:30.9014820Z 'Fusion196.Mixed.checked2' does not depend on any axioms
2026-12-29T03:56:30.9015348Z 'Fusion196.Mixed.rejected7' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:56:30.9015967Z 'Fusion196.Mixed.no_return7' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:56:30.9016483Z 'Fusion196.Mixed.adaptive7' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:56:30.9016950Z 'Fusion196.Mixed.propagate' depends on axioms: [propext, Quot.sound]
2026-12-29T03:56:30.9017329Z 'Fusion196.Mixed.reject' depends on axioms: [propext, Quot.sound]
2026-12-29T03:56:30.9017637Z 'Fusion196.Mixed.policy_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:56:30.9017990Z 'Fusion196.Mixed.reject_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:56:30.9018313Z 'Fusion196.Mixed.rejected8' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:56:30.9018639Z 'Fusion196.Mixed.rejected16' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:56:30.9018961Z 'Fusion196.Mixed.no_return8' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:56:30.9019491Z 'Fusion196.Mixed.no_return16' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:56:30.9020004Z 'Fusion196.Mixed.adaptive8' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:56:30.9020525Z 'Fusion196.Mixed.adaptive16' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:56:30.9021062Z COMPILED MixedProducts 9dcf04ea8f8788caa843f17233d559895e273e8cf56eb8625e463726be9c1d82
2026-12-29T03:57:15.4876304Z KERNEL MixedProducts 0
2026-12-29T03:57:23.0792397Z IMPORTED_AUDIT MixedProducts 14 PASS
```

The direct printed axiom lists use only `propext`, `Classical.choice` and `Quot.sound`. The serial job also reports 35 successful replays of canonical provider modules. This checkpoint does not decide the universal DFA question or decimal 196.
