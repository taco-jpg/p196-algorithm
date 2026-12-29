# MixedGrid verification grid1

A single subsequence of the mixed ray has arbitrarily late simultaneous witnesses for every finite prefix of its cuts. At every size k all cuts from k on in that finite selection have the same physical carry state at every depth below k. The proof first stabilizes each finite square of carry codes, then selects increasingly many columns of agreement. This imports MixedRay at `4734e381140b2022e91d778f1c607219581ba872`. Lean reported unused binder names at lines 116 and 117.

## Frozen inputs

- [Source aa44898bd050](https://github.com/taco-jpg/p196-algorithm/blob/aa44898bd050e444bffbb01024edf098f6aa6c3a/research/checkpoints/folded-dfa-196-fusion/mixed-products-588/drafts/01/MixedGrid.lean.txt) with Git blob `c46f971466ab50c6011aed5bb8ac441b22701762`
- Canonical imports from `2243e27cd9d8ec477c9c900cb7fc1a2daecdb008`
- [Serial CI](https://github.com/taco-jpg/p196-algorithm/actions/runs/52446906862/job/162243251090) at `8aa7158e238aabeed8cb215e523ed5fe52d5a4e5`
- Lean 4.19.0, x86-64 Linux, commit `6caaee842e94`
- [lean4checker e11f65c651ed](https://github.com/leanprover/lean4checker/tree/e11f65c651edd58d68ba260015d2bfde5102cd7f)

## Verification

The runner staged the source as `MixedGrid.lean` in the compiled provider directory. It used these commands with that directory on `LEAN_PATH` and the pinned checker on the executable path.

```sh
lean -j1 -DElab.async=false -o MixedGrid.olean MixedGrid.lean
lean4checker MixedGrid
```

The following lines are the module-specific log extract. The aggregate run includes other independent submissions. The record covers this module only.

```text
2026-12-29T04:15:28.4226011Z INTAKE aa44898bd050e444bffbb01024edf098f6aa6c3a research/checkpoints/folded-dfa-196-fusion/mixed-products-588/drafts/01/MixedGrid.lean.txt MixedGrid c46f971466ab50c6011aed5bb8ac441b22701762
2026-12-29T04:15:28.4227870Z SOURCE MixedGrid 9d804e4bb3ede7c9a7be287d9dde892f4e3f00fca865424e2212eed0ce275989
2026-12-29T04:15:29.4462297Z 'Fusion196.MixedRay.rectangle' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:15:29.4463131Z 'Fusion196.MixedRay.sync' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:15:29.4463974Z 'Fusion196.MixedRay.grid' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:15:29.4464580Z COMPILED MixedGrid ed845f153a199a41433e213e9e7424988fc9cb7380fbb15956227c130875fa86
2026-12-29T04:17:15.4344375Z KERNEL MixedGrid 0
2026-12-29T04:17:43.5764555Z IMPORTED_AUDIT MixedGrid 3 PASS
```

The direct printed axiom lists use only `propext`, `Classical.choice` and `Quot.sound`. The serial job also reports 34 successful replays of canonical provider modules. This checkpoint does not decide the universal DFA question or decimal 196.
