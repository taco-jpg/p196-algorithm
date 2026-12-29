# MixedRay verification ray2

One common sequence of strictly growing nonempty prefixes occurs at arbitrarily late actual rows. From index k on, every k-state transition action agrees for every initial state. Every finite mixture of later gaps can precede any actual continuation at a later cut, and every such word is accepted by any original size-k certificate. This imports OrbitCuts at `2de285f8b34e8f51973e40a4fb413507fad101e0` and UniversalProfiles at `7e76ef6010766254d590bbd3ccc7bc7a0b02bba9`.

## Frozen inputs

- [Source 4734e381140b](https://github.com/taco-jpg/p196-algorithm/blob/4734e381140b2022e91d778f1c607219581ba872/research/checkpoints/folded-dfa-196-fusion/mixed-products-588/drafts/02/MixedRay.lean.txt) with Git blob `ccdd6087e6f39fa81cb0cb6bbf93f00fa7bd1789`
- Canonical imports from `2243e27cd9d8ec477c9c900cb7fc1a2daecdb008`
- [Serial CI](https://github.com/taco-jpg/p196-algorithm/actions/runs/52446906862/job/162243251090) at `8aa7158e238aabeed8cb215e523ed5fe52d5a4e5`
- Lean 4.19.0, x86-64 Linux, commit `6caaee842e94`
- [lean4checker e11f65c651ed](https://github.com/leanprover/lean4checker/tree/e11f65c651edd58d68ba260015d2bfde5102cd7f)

## Verification

The runner staged the source as `MixedRay.lean` in the compiled provider directory. It used these commands with that directory on `LEAN_PATH` and the pinned checker on the executable path.

```sh
lean -j1 -DElab.async=false -o MixedRay.olean MixedRay.lean
lean4checker MixedRay
```

The following lines are the module-specific log extract. The aggregate run includes other independent submissions. The record covers this module only.

```text
2026-12-29T04:15:27.3713516Z INTAKE 4734e381140b2022e91d778f1c607219581ba872 research/checkpoints/folded-dfa-196-fusion/mixed-products-588/drafts/02/MixedRay.lean.txt MixedRay ccdd6087e6f39fa81cb0cb6bbf93f00fa7bd1789
2026-12-29T04:15:27.3715347Z SOURCE MixedRay 86c117d74b0895f8d4d9fcd1bb423f0d72c487be59c13242bc9b443e9f212b6a
2026-12-29T04:15:28.2668043Z 'Fusion196.MixedRay.stems' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:15:28.2669038Z 'Fusion196.MixedRay.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:15:28.2669857Z 'Fusion196.MixedRay.universal_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:15:28.2670849Z 'Fusion196.MixedRay.agreement' depends on axioms: [propext, Quot.sound]
2026-12-29T04:15:28.2671473Z 'Fusion196.MixedRay.mixes' depends on axioms: [propext, Quot.sound]
2026-12-29T04:15:28.2672060Z 'Fusion196.MixedRay.actual_mix' depends on axioms: [propext, Quot.sound]
2026-12-29T04:15:28.2672774Z COMPILED MixedRay c7db5da3f84c4480678bf7d1a224e7a6f85002fe73c0c3259b8d994fc149dd24
2026-12-29T04:17:14.8188741Z KERNEL MixedRay 0
2026-12-29T04:17:43.3209405Z IMPORTED_AUDIT MixedRay 6 PASS
```

The direct printed axiom lists use only `propext`, `Classical.choice` and `Quot.sound`. The serial job also reports 34 successful replays of canonical provider modules. This checkpoint does not decide the universal DFA question or decimal 196.
