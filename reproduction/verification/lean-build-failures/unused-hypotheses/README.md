# Strict Lean build failure: unused public hypotheses

Status: failed native build, preserved diagnostic archive, source repairs independently checked. Fresh compilation and official kernel replay of the repaired sources remain pending in the separate verification run.

The strict Lean 4.19 build stopped at two unused public hypotheses. Each repair inserts one anonymous local reference inside the existing proof. The public theorem statements, hypothesis names, imports, options, remaining source bytes stay literal. The complete repair dependency closure contains 54 modules; the two affected files contain 23 written declarations plus three original axiom queries.

| Source | Reported hypothesis | Proof-local insertion |
| --- | --- | --- |
| [Centre boundary flux](../../../../lean/P196/DigitCarry/Flux/CentreBoundaryFlux/Physical.lean) | `hh` in `even_new_midpoint` | `have _ := hh` |
| [Even-base band budgets](../../../../lean/P196/DigitCarry/RunDynamics/BandBudgets/EvenBase.lean) | `hb` in `even_base_phase` | `have _ := hb` |

## Preserved evidence

Run `53313093516`, attempt `1`, common06 job `165135062128`, diagnostic artifact `18476771217`. The exact original ZIP contains 737 members, totals 3,096,825 bytes, SHA256 `89706f751175989d6ff44711afddaec54949672b4c0f45e5c16d722fd092a957`.

- [ARCHIVE.json](ARCHIVE.json): exact ten-part reconstruction manifest.
- [compile-stdout.log](compile-stdout.log): complete compiler output, including both original errors.
- [job.log](job.log): complete original workflow job log.
- [REPAIR.json](REPAIR.json): source pairs, dependency closure, actual installation evidence, independent review identities.
- [RESTORATION.json](RESTORATION.json): actual byte-exact original ZIP restoration.
- [REFUSALS.json](REFUSALS.json): five actual corruption, ordering, missing-input, duplicate-key, overwrite refusals.

## Restore the original diagnostic archive

Run from this directory with an unused output filename:

```sh
python3 restore_failure_archive.py ARCHIVE.json restored-original-failure.zip
```

The offline reader verifies every carrier, every decoded range, the complete compressed stream, the complete original ZIP, then the written file. Archive extraction is separate. The computed whole-ZIP Git identity is a content identity; the recoverable Git objects are the ten text carriers named in the manifest.

The failed partial product `18475729789` supplies zero inherited verification credit. P196 remains unresolved.
