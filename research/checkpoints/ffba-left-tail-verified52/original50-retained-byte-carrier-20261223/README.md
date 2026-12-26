# Original50 retained-byte carrier and offline copy proposal

All 50 requested accepted source/object pairs have been restored from retained Library archives and matched to the exact historical core613 tuples. The complete old 613 prefix is also literal in the freshly read current 614 catalog. This packet changes no accepted theorem, object, receipt, intake, or catalog.

## Fixed result

The 100 canonical files contain 592,319 source bytes and 56,797,192 object bytes, totaling 57,389,511 bytes. The deterministic ZIP is 19,389,145 bytes, SHA256 db7994217c4797a1b34be733e69cde7636be21441e060a92f63fa5e9822b6445. It contains 107 members: the 100 canonical files and seven metadata files. Every member was compared byte-for-byte after ZIP creation. The archive was saved once in Library as libfile_9f03300b5b788191aff85c3254540102, version0.

## Transport

The 74 binary parts are ordinary Git blobs, each pinned by length, SHA256 and Git blob identity in carrier_spec.json. They require no signed URL, account token, artifact endpoint, or new Library materialization on the runner. A reviewed checkout supplies the parts; copy_original50.py itself performs no network access.

The proposed invocation is:

```sh
python3 <checked-out-packet>/copy_original50.py --work <fresh-absolute-work-directory>
```

The work directory must not exist, its parent must exist, and it must be disjoint from the checked-out packet. Absolute paths must use one POSIX root and contain no symlink ancestors. The provider verifies the pinned authority/request/manifest, all 74 parts, the exact 107-member ZIP, and every output hash. It creates only the 50 source/object pairs under work/lean, sets mode0444, and preserves a copy receipt on success or partial failure.

The single local byte-copy check passed with 50 pairs, zero network calls and no compiler or checker. Its complete receipt and selected-member record are included. No tests or actions execute an accepted proof.

## Custody

MANIFEST.json retains every selected member's original archive filename, Library ID/version, ZIP hash, member path, member length and member hash. The eighteen complete archive audits covered 3,189 members and 114,092,905 compressed bytes. A nineteenth B17 archive was used only to read a custody link.

The whole-ZIP hashes for Heads and Original40 were newly observed from authorized retained Library bytes; their selected source/object hashes were already fixed independently by the request and accepted catalog. This distinction is explicit in archive_custody.json. The final restoration summary supersedes the earlier local metadata-copy hashes; that documentary correction remains in history.

## Integration boundary

Historical copy227 and its 607 authority contract remain unchanged. This is an additional copy-only component. No workflow or ref is created here, and Root retains native activation and original-result intake.

A future physical target still needs its exact full import closure. The 50-pair closure contains 281 accepted pairs; current copy227 plus these50 lacks pre514 ordinals 444,448,459,464,467. All five exact member identities are already in the retained original38 index and are listed as an inactive selection proposal. No payload was reacquired for that proposal. Adding those five to the existing 227 selection would yield 232 baseline pairs and 282 combined copies, including one already-selected pair outside this particular 281-pair closure.

The local environment's unchanged memory guard remains unsatisfied. No local Lean runtime was installed or executed, and no guard was lowered.
