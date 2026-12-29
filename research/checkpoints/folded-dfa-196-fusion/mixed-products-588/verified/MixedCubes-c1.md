# MixedCubes verification c1

If the initial blocks fail to commute, the mixed trajectory either permits every independent Boolean slot swap injectively at every height, or loses that property at a height admitting cubes of distinct legal accepted predecessors with one common successor for each slot count. The initial commuting case remains possible. This imports MixedTime at `f62a7342c6ecdfdf2da7f12f8ca84feae997085d`.

## Frozen inputs

- [Source 4115dc847328](https://github.com/taco-jpg/p196-algorithm/blob/4115dc84732830ff1e4d9df730db40e246d30048/research/checkpoints/folded-dfa-196-fusion/mixed-products-588/drafts/01/MixedCubes.lean.txt) with Git blob `f47f484ebacf76651f7c733250ab1859ef0ea700`
- Canonical imports from `2243e27cd9d8ec477c9c900cb7fc1a2daecdb008`
- [Serial CI](https://github.com/taco-jpg/p196-algorithm/actions/runs/52446173858/job/162240824442) at `553eac5b33737e6242f03002e1cfeaf44bb31762`
- Lean 4.19.0, x86-64 Linux, commit `6caaee842e94`
- [lean4checker e11f65c651ed](https://github.com/leanprover/lean4checker/tree/e11f65c651edd58d68ba260015d2bfde5102cd7f)

## Verification

The runner staged the source as `MixedCubes.lean` in the compiled provider directory. It used these commands with that directory on `LEAN_PATH` and the pinned checker on the executable path.

```sh
lean -j1 -DElab.async=false -o MixedCubes.olean MixedCubes.lean
lean4checker MixedCubes
```

The following lines are the module-specific log extract. The aggregate run includes other independent submissions. The record covers this module only.

```text
2026-12-29T04:09:30.2052020Z INTAKE 4115dc84732830ff1e4d9df730db40e246d30048 research/checkpoints/folded-dfa-196-fusion/mixed-products-588/drafts/01/MixedCubes.lean.txt MixedCubes f47f484ebacf76651f7c733250ab1859ef0ea700
2026-12-29T04:09:30.2053255Z SOURCE MixedCubes 61109d231dd92022f8cefe7f1d730e258725661becc64867220bec939d02d05f
2026-12-29T04:09:30.7956879Z 'Fusion196.MixedTime.distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:30.7957450Z 'Fusion196.MixedTime.direct_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:30.7958097Z 'Fusion196.MixedTime.padded_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:30.7958927Z 'Fusion196.MixedTime.first_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:30.7959528Z 'Fusion196.MixedTime.dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:30.7959999Z 'Fusion196.MixedTime.actual_split' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:30.7960478Z COMPILED MixedCubes 44fffb3b65c034265683babb710b9b87aa77b080d7d6b450df9b564af3a9c4c2
2026-12-29T04:10:58.4166845Z KERNEL MixedCubes 0
2026-12-29T04:11:15.9725598Z IMPORTED_AUDIT MixedCubes 6 PASS
```

The direct printed axiom lists use only `propext`, `Classical.choice` and `Quot.sound`. The serial job also reports 34 successful replays of canonical provider modules. This checkpoint does not decide the universal DFA question or decimal 196.
