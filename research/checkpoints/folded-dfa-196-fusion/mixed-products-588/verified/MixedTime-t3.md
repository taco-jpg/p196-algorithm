# MixedTime verification t3

At every actual row satisfying the explicit width bound, three equal DFA and carry cuts yield two positive-length blocks. Every order of the blocks is legal and accepted, with one exact trajectory family through all time heights. The second length increases by twice the first length at each height. The simultaneous balance equations hold also for commuting blocks. This imports MixedProducts at `a5402e433c1131288453cbeaead11c5d0016085a` and OrbitBands at `1e8d3ff19d3127b84a592f95b0cf686e465d9aa9`, with OrbitCuts at `2de285f8b34e8f51973e40a4fb413507fad101e0`.

## Frozen inputs

- [Source f62a7342c6ec](https://github.com/taco-jpg/p196-algorithm/blob/f62a7342c6ecdfdf2da7f12f8ca84feae997085d/research/checkpoints/folded-dfa-196-fusion/mixed-products-588/drafts/03/MixedTime.lean.txt) with Git blob `1cd9229a6507587c245852a445647666241c09db`
- Canonical imports from `2243e27cd9d8ec477c9c900cb7fc1a2daecdb008`
- [Serial CI](https://github.com/taco-jpg/p196-algorithm/actions/runs/52446173858/job/162240824442) at `553eac5b33737e6242f03002e1cfeaf44bb31762`
- Lean 4.19.0, x86-64 Linux, commit `6caaee842e94`
- [lean4checker e11f65c651ed](https://github.com/leanprover/lean4checker/tree/e11f65c651edd58d68ba260015d2bfde5102cd7f)

## Verification

The runner staged the source as `MixedTime.lean` in the compiled provider directory. It used these commands with that directory on `LEAN_PATH` and the pinned checker on the executable path.

```sh
lean -j1 -DElab.async=false -o MixedTime.olean MixedTime.lean
lean4checker MixedTime
```

The following lines are the module-specific log extract. The aggregate run includes other independent submissions. The record covers this module only.

```text
2026-12-29T04:09:27.9576082Z INTAKE f62a7342c6ecdfdf2da7f12f8ca84feae997085d research/checkpoints/folded-dfa-196-fusion/mixed-products-588/drafts/03/MixedTime.lean.txt MixedTime 1cd9229a6507587c245852a445647666241c09db
2026-12-29T04:09:27.9577893Z SOURCE MixedTime 6a85d3e697ea6e7512850ca6d0da3356a34f8d28d2343976f022a668950358b3
2026-12-29T04:09:30.0987213Z 'Fusion196.MixedTime.enclosed' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:30.0988098Z 'Fusion196.MixedTime.transport' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:30.0988868Z 'Fusion196.MixedTime.orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:30.0989488Z 'Fusion196.MixedTime.sizes' depends on axioms: [propext]
2026-12-29T04:09:30.0990031Z 'Fusion196.MixedTime.balance' depends on axioms: [propext, Quot.sound]
2026-12-29T04:09:30.0990706Z 'Fusion196.MixedTime.twice' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:30.0991476Z 'Fusion196.MixedTime.assemble' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:30.0992284Z 'Fusion196.MixedTime.mixed_heights' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:30.0993972Z COMPILED MixedTime 4f0e6cfd53a28edf715413d365b971989a1c7dfbcdb28df76789c3d16b72082f
2026-12-29T04:10:58.1522764Z KERNEL MixedTime 0
2026-12-29T04:11:15.6696816Z IMPORTED_AUDIT MixedTime 8 PASS
```

The direct printed axiom lists use only `propext`, `Classical.choice` and `Quot.sound`. The serial job also reports 34 successful replays of canonical provider modules. This checkpoint does not decide the universal DFA question or decimal 196.
