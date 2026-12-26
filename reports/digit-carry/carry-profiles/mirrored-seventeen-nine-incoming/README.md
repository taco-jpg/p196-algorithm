# Mirrored seventeen-nine incoming: exact scope and original evidence

This report accompanies [the canonical module](../../../../lean/P196/DigitCarry/CarryProfiles/MirroredSeventeenNineIncoming.lean), [the named fragment](../../../../lean/registry.d/digit-carry/carry-profiles/MirroredSeventeenNineIncoming.json), and [the short result](../../../../results/digit-carry/carry-profiles/MirroredSeventeenNineIncoming.md). The subject is mirrored incoming profiles in digit and carry arithmetic. The source body, original namespace and full theorem statement are unchanged. Canonical module verification is pending; the original accepted module and its evidence remain separate. See the [repository guide](../../../../README.md) for the surrounding mathematical organization.

## Endpoint and all hypotheses

`P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.physical_mirrored_seventeen_nine_incoming`

The exact complete public declaration is preserved in [public-endpoint.lean.txt](public-endpoint.lean.txt). The original expanded example and one endpoint axiom print are preserved byte for byte in [original-imported-audit.lean.txt](original-imported-audit.lean.txt). The audit has 3,630 bytes and SHA-256 `065ee2447f06055fa85c0c55057486e3bef25f438888d2c8305cb2c9faa285d4`.

There are 33 ordered arguments:

```text
a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hAPreviousBack hABack hALow hUL hUB hTL hTB hRL hRB
```

The same `a,e,u` rows are admissible at widths `A,E,L`; `E=A+1`, `L=E+1`; both upstream rows grow and transport to the next named row; U, T and R do not grow. The room condition is `m+1<A`. At the previous index, E is 17, A is 9, and the specified E/A carry values are retained. At `k=m+1`, the three low cuts are `010` and reflected cuts are `101`. The declaration makes no actual-orbit occurrence assumption and proves no occurrence conclusion.

## Complete conclusion

At `k=m+1`, E is at most 8, U=E+8, A=E+10, E reflected/next-low carries are `0/0`, and A reflected/next-low carries are `1/1`. The four incoming families are `(U,E,A)=(9,1,11),(12,4,14),(13,5,15),(14,6,16)`; U's next low carry is respectively 0,1,1,1.

Only if the conclusion-side Q cover `Q k=9 or 10 or 11 or 14` holds, the following complete rows apply. “Back” means the actual carry at `L-(k+1)`; “low” means the actual carry at `k+1`.

| U_k | T_k | R_k | Q_k | U back | T back | R back | U low | T low | R low |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 9 | 9 | 9 | 9 | 1 | 0 | 1 | 0 | 1 | 0 |
| 12 | 4 | 9 | 9 | 0 | 0 | 1 | 1 | 0 | 0 |
| 13 | 6 | 14 | 9 | 0 | 1 | 1 | 1 | 0 | 1 |
| 13 | 7 | 15 | 10 | 1 | 0 | 0 | 1 | 0 | 1 |
| 13 | 7 | 15 | 11 | 1 | 0 | 1 | 1 | 0 | 1 |
| 14 | 8 | 17 | 14 | 0 | 0 | 0 | 1 | 0 | 1 |
| 14 | 9 | 9 | 9 | 1 | 0 | 1 | 1 | 1 | 0 |

These rows are a correlated necessary profile. No free-carry replacement, realizability, recurrence, selected-index improvement, or actual196 theorem is asserted.

## Original verification scope

Controller/head `3894e542e87997f6e05cf1aed27589a7498b06c1`, workflow run `51951524217`, attempt 1, job `160624276555` executed exactly three new native stages for one module and one full endpoint. This was a complete check of that module's exported theorem, not a full check of the entire repository or a claim about a later combined main tree.

The original copied dependency was `P196.Foundations.LychrelDigitSums`: source 218,799 bytes / `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`, object 13,922,984 bytes / `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`, trace 24,198 bytes / `9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea`. Old compilation and replay counts are both zero.

Every original stage used one thread, 8,589,934,592 bytes maximum memory, 1,200 CPU seconds and 1,200 wall seconds. Compilation and audit used `-DwarningAsError=true -j1`. Replay and audit read the original 2,250,032-byte object with SHA-256 `bc32adc65bf3a3d63fb94ff9597035f1a0cce67cea5143eab32630c3bfc11fcf`. The trace for this new target was absent and is not claimed. Axioms were exactly `propext`, `Classical.choice`, and `Quot.sound`.

The historical commands below describe the accepted original environment. They are evidence, not instructions to restart the original job.

### Original compile

```json
[
  "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",
  "-DwarningAsError=true",
  "-j1",
  "-o",
  "/home/runner/work/_temp/r91-mirrored-seventeen-nine-incoming-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredSeventeenNineIncoming.olean",
  "/home/runner/work/_temp/r91-mirrored-seventeen-nine-incoming-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredSeventeenNineIncoming.lean"
]
```

Exit 0; 14.866569881 seconds. Source `67ca36e5a9293f0ef8c6b9b9dbd905bb3f7b0df01425234ea2d8e406287227bc`; object `bc32adc65bf3a3d63fb94ff9597035f1a0cce67cea5143eab32630c3bfc11fcf`; log `3ddcc44f7e8751777d7d8a08950264333d60dc6d37e01e28cf77412ae9b3a212`.

### Original replay

```json
[
  "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker",
  "-v",
  "P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming"
]
```

Exit 0; 8.843685869 seconds. Source `67ca36e5a9293f0ef8c6b9b9dbd905bb3f7b0df01425234ea2d8e406287227bc`; object `bc32adc65bf3a3d63fb94ff9597035f1a0cce67cea5143eab32630c3bfc11fcf`; log `f90662013ba7479033beacc446e1e759f02bbc1fc55ef9022a1ec97d6fb645a6`.

### Original audit

```json
[
  "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",
  "-DwarningAsError=true",
  "-j1",
  "/home/runner/work/_temp/r91-mirrored-seventeen-nine-incoming-run/modules/00-ElevenFiveFourMirroredSeventeenNineIncoming/ImportedAudit.lean"
]
```

Exit 0; 0.367296933 seconds. Source `67ca36e5a9293f0ef8c6b9b9dbd905bb3f7b0df01425234ea2d8e406287227bc`; object `bc32adc65bf3a3d63fb94ff9597035f1a0cce67cea5143eab32630c3bfc11fcf`; log `3ddcc44f7e8751777d7d8a08950264333d60dc6d37e01e28cf77412ae9b3a212`.

The exact current-stage records, logs, dependency snapshot and runtime receipt are in [original-native-records.json](original-native-records.json). The runtime receipt preserves the earlier catalogue failure of the tool-package workflow; that packaging outcome is not silently converted into a mathematical pass.

## Immutable original custody and review

- Accepted custody commit: [`b72c528b4288e9776d6d5c41196e6b3d65858267`](https://github.com/taco-jpg/p196-algorithm/blob/b72c528b4288e9776d6d5c41196e6b3d65858267/reports/research/Direct196Nongrowth/MirroredSeventeenNineIncomingR3/51951524217_1)
- Root acceptance: [original-native-acceptance.json](original-native-acceptance.json), Git `f93b69f1ed46931473590e7d7ee4aa929a54ff2d`
- Original member manifest: [original-console-members.json](original-console-members.json), Git `80c0889bdcdd078d4cff4f1cefb287fa2b92aa29`
- Original whole job log: [Git `180e4870c6602c9815112a445f2cf274161c3929`](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/180e4870c6602c9815112a445f2cf274161c3929)
- R3 source delta review: [Git `0ed21f10ee498773f707e94c1e450f9029ed3e26`](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/0ed21f10ee498773f707e94c1e450f9029ed3e26), 126 checks and 12 findings, retaining the earlier complete source and repair reviews
- Independent controller review: [Git `603d87e96001f0bb5dee586c5d6dc8e3a3957bd9`](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/603d87e96001f0bb5dee586c5d6dc8e3a3957bd9)
- Manager 309's event 9493 corroboration: [Git `d549e2418c1d4223def56666aac0cb7d13eb7641`](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/d549e2418c1d4223def56666aac0cb7d13eb7641); the authenticated event is preserved in [the peer coordination record](https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/3df0b006fc0e71cace7829a29b1088988c523fc1)

Root's original collection was one whole-log acquisition and zero proof-archive acquisitions. This publication preparation made neither acquisition. Object Git identity is cross-bound to actual custody and the original stage receipts; this preparation does not claim a new independent binary-object read.

## Publication status and later checks

This source component is proposed against the migrated assembly `f359cf6dde3e9f053b8dbe835c1c27b8cfddd773`. Its canonical module is `P196.DigitCarry.CarryProfiles.MirroredSeventeenNineIncoming`; the namespace and declaration remain `P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming`. The original custody contains no active registry fragment for this theorem. The new subject registry binds the canonical module to the unchanged endpoint and its exact local scope.

The complete original source and six historical evidence/type files are retained byte for byte. The original imported audit retains its original module import and is explicitly historical. A separate [canonical imported audit](../../../../reproduction/digit-carry/carry-profiles/mirrored-seventeen-nine-incoming/ImportedAudit.lean) changes only that import. After the normal repository build, run it from `lean/` with `lake env lean ../reproduction/digit-carry/carry-profiles/mirrored-seventeen-nine-incoming/ImportedAudit.lean`.

Fresh compilation, official kernel replay, endpoint axiom auditing and the final combined-tree checks remain required. No new native outcome is asserted by this source proposal. The active full migration run is unchanged. Generated catalogs must be regenerated after the actual component is adopted.

Catalog associations are provided by the matching result stem, exact registry endpoint-module map and `origin.source` links. Generated outputs must come from `research_catalog.OUTPUTS`; none is hand-edited here. Original local native acceptance and any later combined-source publication checks remain separate.
