# Exact positive insertion criterion

For every N and every arbitrary coloring of pair strings by functions from Fin N to Fin N, consider paths from the original seed. The steps are actual legal updates or insertions of a nonempty string at a chosen factor whose color stays unchanged under right extension. Contexts and the exact center are preserved during each edit. The theorem no_finite_iff_positive proves that existence of a path to a legal bad fold for every such coloring is equivalent to the original unrestricted impossibility statement. The universal path-existence premise remains open.

Lean 4.19.0 compiled the source files below. The independent checker and imported axiom audits passed for these modules. Other drafts in the shared jobs are outside this receipt. The unrestricted question remains open.

The import base is 2243e27cd9d8ec477c9c900cb7fc1a2daecdb008. The independent checker is lean4checker at e11f65c651edd58d68ba260015d2bfde5102cd7f. [Read the serial job log](https://github.com/taco-jpg/p196-algorithm/actions/runs/52446173858/job/162240824442).

| Module | Verified source | Git blob |
| --- | --- | --- |
| PositiveHigman | [676495f132a2](https://github.com/taco-jpg/p196-algorithm/blob/676495f132a2b289523bffd24d7d7b289df192eb/research/checkpoints/folded-dfa-196-fusion/periodic-cuts-586/drafts/02/PositiveHigman.lean.txt) | c0a54f0c989f62b97a80359474d0a04b58b6ad08 |
| PositiveResiduals | [2fa5a4832302](https://github.com/taco-jpg/p196-algorithm/blob/2fa5a48323022b77f514461cc9b7539066b17230/research/checkpoints/folded-dfa-196-fusion/periodic-cuts-586/drafts/01/PositiveResiduals.lean.txt) | adee74758cbb12e258815a85632b60db1575b256 |
| PositiveInsertion | [4bce84e0a217](https://github.com/taco-jpg/p196-algorithm/blob/4bce84e0a217e7276425c99a2f1067cc9ed7d06b/research/checkpoints/folded-dfa-196-fusion/periodic-cuts-586/drafts/02/PositiveInsertion.lean.txt) | d97414707168a03fb956b132b5a8c8bfefb95f51 |

The runner copies each pinned file to its module name with the .lean extension, builds its direct import closure and sets LEAN_PATH to the output directory. For each module M the verification commands are

```sh
lean -j1 -DElab.async=false -o "$M.olean" "$M.lean"
lean4checker "$M"
lean -j1 ImportedAudit.lean
```

ImportedAudit.lean imports M and reruns the listed axiom queries. The log excerpts include source and object hashes, all top-level axiom queries, the checker exit and the imported audit result.

```text
2026-12-29T04:09:04.4246190Z INTAKE 676495f132a2b289523bffd24d7d7b289df192eb research/checkpoints/folded-dfa-196-fusion/periodic-cuts-586/drafts/02/PositiveHigman.lean.txt PositiveHigman c0a54f0c989f62b97a80359474d0a04b58b6ad08
2026-12-29T04:09:04.4247718Z SOURCE PositiveHigman 08fd64b34e22933fb76ad2a74e371a83849b97beac9aa45c49838cf4322cb45a
2026-12-29T04:09:05.1414333Z 'Fusion196.Positive.subsequence' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:05.1417348Z 'Fusion196.Positive.higman' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:05.1420786Z 'Fusion196.Positive.fin_wqo' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:05.1421576Z 'Fusion196.Positive.product_wqo' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:05.1422377Z 'Fusion196.Positive.pair_eq_wqo' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:05.1423190Z COMPILED PositiveHigman 5345762b04ac23bdc06d06dccf231fb2fc9717ce6637da94ba219eae593998a1
2026-12-29T04:10:47.8072227Z KERNEL PositiveHigman 0
2026-12-29T04:11:12.4765925Z IMPORTED_AUDIT PositiveHigman 5 PASS
2026-12-29T04:09:05.2280942Z INTAKE 2fa5a48323022b77f514461cc9b7539066b17230 research/checkpoints/folded-dfa-196-fusion/periodic-cuts-586/drafts/01/PositiveResiduals.lean.txt PositiveResiduals adee74758cbb12e258815a85632b60db1575b256
2026-12-29T04:09:05.2282318Z SOURCE PositiveResiduals aa94d48d0c06a0e8775d58e896c1a1e507179a79e2c8a29cd540e21f89a7de71
2026-12-29T04:09:05.6368097Z 'Fusion196.Positive.finite_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:05.6368916Z 'Fusion196.Positive.of_representatives' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:05.6369644Z 'Fusion196.Positive.recognize' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:05.6370171Z 'Fusion196.Positive.recognize_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:05.6370696Z COMPILED PositiveResiduals 539957152c8404769ddb0c2390097566b7ea2d56e7d16dc4443d3b95928accb6
2026-12-29T04:10:48.0715640Z KERNEL PositiveResiduals 0
2026-12-29T04:11:12.6931333Z IMPORTED_AUDIT PositiveResiduals 4 PASS
2026-12-29T04:09:07.9611322Z INTAKE 4bce84e0a217e7276425c99a2f1067cc9ed7d06b research/checkpoints/folded-dfa-196-fusion/periodic-cuts-586/drafts/02/PositiveInsertion.lean.txt PositiveInsertion d97414707168a03fb956b132b5a8c8bfefb95f51
2026-12-29T04:09:07.9612523Z SOURCE PositiveInsertion 246e52111c593babceab8f60f9909b1dda378786df9176da6a1e3fc85df4ff9e
2026-12-29T04:09:08.7797782Z 'Fusion196.Positive.pack_valid' depends on axioms: [propext, Quot.sound]
2026-12-29T04:09:08.7798620Z 'Fusion196.Positive.no_dfa_forces' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:08.7799345Z 'Fusion196.Positive.excludes' depends on axioms: [propext, Quot.sound]
2026-12-29T04:09:08.7800058Z 'Fusion196.Positive.painted_wqo' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:08.7800663Z 'Fusion196.Positive.painted_grows' depends on axioms: [propext]
2026-12-29T04:09:08.7801261Z 'Fusion196.Positive.action_wqo' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:08.7802006Z 'Fusion196.Positive.insertion_necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:08.7802758Z 'Fusion196.Positive.no_finite_iff_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:09:08.7803555Z COMPILED PositiveInsertion dac815b7f0a2752befb704afa2ef5e5e70286b233bf530976c2cace61f9ddab6
2026-12-29T04:10:48.7004350Z KERNEL PositiveInsertion 0
2026-12-29T04:11:13.3491932Z IMPORTED_AUDIT PositiveInsertion 8 PASS
```
