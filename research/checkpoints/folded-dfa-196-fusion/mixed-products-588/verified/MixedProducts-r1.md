# MixedProducts verification r1

For any original closed, safe DFA accepting the 196 seed, the states reached after 8 and after 16 cannot return under any nonempty concatenation of their respective two generator words. Even a state-dependent policy selecting a different nonempty list of generators at each state must identify distinct states reachable from the stated root. The proof uses the time-15 and time-16 words in the existing forward chain. A common transducer cut permits every order of the interior labels, with separate first and last boundary carries. The fixed rejection depths are four and three.

## Frozen inputs

- [Source 3d7a632075d0](https://github.com/taco-jpg/p196-algorithm/blob/3d7a632075d0bf3d58bdc7686ad0295ea08ba1b4/research/checkpoints/folded-dfa-196-fusion/mixed-products-588/drafts/01/MixedProducts.lean.txt) with Git blob `aa3e8b04a5eb9e4679a20f36ce0044b16fff5cba`
- Canonical imports from `2243e27cd9d8ec477c9c900cb7fc1a2daecdb008`
- [Serial CI](https://github.com/taco-jpg/p196-algorithm/actions/runs/52443879780/job/162233171834) at `6a7b6abdb6df652ee526b3c06c9bc0baa32fa981`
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
2026-12-29T03:51:32.6021410Z INTAKE 3d7a632075d0bf3d58bdc7686ad0295ea08ba1b4 research/checkpoints/folded-dfa-196-fusion/mixed-products-588/drafts/01/MixedProducts.lean.txt MixedProducts aa3e8b04a5eb9e4679a20f36ce0044b16fff5cba
2026-12-29T03:51:39.3561373Z SOURCE MixedProducts 33c5a2249e431f117d3fb01702349447d1f82b47747235362a1264fde2744840
2026-12-29T03:51:42.8767586Z 'Fusion196.Mixed.propagate' depends on axioms: [propext, Quot.sound]
2026-12-29T03:51:42.8769057Z 'Fusion196.Mixed.reject' depends on axioms: [propext, Quot.sound]
2026-12-29T03:51:42.8770413Z 'Fusion196.Mixed.policy_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:51:42.8771583Z 'Fusion196.Mixed.reject_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:51:42.8772710Z 'Fusion196.Mixed.rejected8' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:51:42.8774237Z 'Fusion196.Mixed.rejected16' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:51:42.8775093Z 'Fusion196.Mixed.no_return8' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:51:42.8775798Z 'Fusion196.Mixed.no_return16' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:51:42.8776448Z 'Fusion196.Mixed.adaptive8' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:51:42.8777156Z 'Fusion196.Mixed.adaptive16' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T03:51:42.9293450Z COMPILED MixedProducts 17a3cf56647f733794d997a9eb740f7bf2548505d783e960aa97d417d245671c
2026-12-29T03:52:42.7862527Z KERNEL MixedProducts 0
```

The direct printed axiom lists use only `propext`, `Classical.choice` and `Quot.sound`. The serial job also reports 34 successful replays of canonical provider modules. This checkpoint does not decide the universal DFA question or decimal 196.
