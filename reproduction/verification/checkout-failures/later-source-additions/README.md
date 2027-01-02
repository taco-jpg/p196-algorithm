# Sparse checkout failure for later source additions

Status: original verification attempt failed before Lean compilation. The 40 antecedent and 44 current fixture cases passed, but eight already-preserved non-Lean files were omitted from the sparse source checkout. No compilation or kernel-replay credit is claimed for this run.

The complete failed run is `53330633627`, run number `1`, attempt `1`, job `165160113857`, at CI commit `b9e0e273a35881e840ab9cdd0f2f332ba5dc09e2`. Its fixed mathematical source was `f26e0eaea05fd05248d1d419d7f5080089a63d7f`.

## Evidence and cause

[checkout-stdout.log](checkout-stdout.log) preserves the whole native Git listing: twelve selected Lean/registry leaves had complete sizes, while two documentation files and six historical source carriers had `BAD` sizes because their objects were absent from the sparse checkout. The strict parser refused this incomplete physical twenty-file boundary. [driver-error.txt](driver-error.txt), [execution.json](execution.json), and [job.log](job.log) retain the original failure and process history.

The proposed correction adds exactly those eight sparse paths. It preserves the mathematical source, all seventeen verification controls, the twenty-file physical boundary, the twelve-file Lean/registry boundary, and every existing compilation, replay, axiom, and resource check. Follow-up caller preparation and any later successful execution have separate evidence; they do not change this attempt's status.

## Recover the exact original artifact

[ARCHIVE.json](ARCHIVE.json) fixes the three independent text carriers and all decoded byte ranges. They preserve artifact `18478742004`: exactly 619,338 bytes, SHA-256 `ab2c431af973a7d3d181092f6b4590053d8d1351215172de9741032170279ffa`, with all 44 original ZIP members and metadata.

```sh
python3 -I -B restore_archive.py restored-original-failure.zip
```

Run from this directory with a new output filename. [restore_archive.py](restore_archive.py) authenticates the fixed manifest, each complete carrier and decoded segment, the complete ZIP, and its written readback. It neither extracts nor executes archive contents. [RESTORATION.json](RESTORATION.json) records the actual exact-byte restoration; [REFUSALS.json](REFUSALS.json) records refusal of an existing output, changed carrier, and changed manifest. [LOCAL_INTEGRITY.json](LOCAL_INTEGRITY.json) records the original whole-file hashes and all-member CRC check.

The computed ZIP Git hash identifies its bytes. The three carrier files are the hosted representation. P196 remains unresolved.
