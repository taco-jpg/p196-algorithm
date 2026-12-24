# Saved depth5–7 prefix refinements

Status: **computational evidence; Lean finite-census certification remains open. P196 is UNDECIDED.**

| Depth | Candidates | Arrows | Cyclic states | Nonreference first-head cyclic states |
|---|---:|---:|---:|---:|
|5|382470|772221|36945|6121|
|6|701955|1388884|40603|316|
|7|771457|1528814|40603|0|

At depth7 the cyclic first head matches the reference across the304-clock. A prefix-deviant304-edge witness remains, with no first-head mismatch. Depth8 was canceled before source generation or execution.

The raw graphs, candidates, exporter output, frozen sources, execution receipts, deletion ranks, SCC assignments 和 witnesses are retained exactly. Earlier computations 和 accepted proofs were not repeated.

## Exact archive reconstruction

The13,865,564-byte ZIP is stored as two ordered binary parts to fit the connector request limit. Individual byte counts 和 hashes are in `archive_parts.json`.

```sh
cat completed_depth5_through_7.zip.part01 completed_depth5_through_7.zip.part02 > completed_depth5_through_7.zip
sha256sum completed_depth5_through_7.zip
```

Whole-file SHA256: `62f024492b9383b56809af397e9ff64e10feafceebb7457f849001d0357c4264`.
The122 payload files plus manifest passed full bytewise ZIP readback. Reassembly performs no mathematical query or proof run.

## Outstanding formal obligation

The Lean certificate must establish base-depth-two domain completeness, depth3–7 lifted-domain completeness, complete edge coverage, positive bidirectional deletion ranks 和 the depth7 rank-zero head lookup. `CERTIFICATE_HANDOFF.json` records the saved byte layout. `COMPUTATIONAL_SUMMARIES.json` is a readable JSON rendering of the original summaries retained inside the exact archive.

The physical periodic-walk adapter 和 minimum-width consumer are separately tracked in [Issue481](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8035785196). These computations do not establish a physical cap exclusion, First228 witness, or seed196 verdict.
