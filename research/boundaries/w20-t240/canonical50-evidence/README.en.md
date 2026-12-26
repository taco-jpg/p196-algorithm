> **English reading copy.** This is a translated presentation of [the preserved source](README.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Accepted50: original canonical evidence

The canonical mathematical gate at source `a7842ebfc74bd383b390c66d07fd2092c1526cfc` passed for 50 modules, 19 projects, and 133 registered endpoints. It reused 40 exact accepted keys and completed 10 first official replays. The resource gate passed. The subsequent maintenance step failed on one historical report path in the Ports checkpoint descriptor. The overall workflow is recorded as **failure**; a separate publication-only recovery is required.

Original run: https://github.com/taco-jpg/p196-algorithm/actions/runs/51635424665  
Original job: https://github.com/taco-jpg/p196-algorithm/actions/runs/51635424665/job/159604799375

## Preserved bytes

[ARCHIVES.json](ARCHIVES.json) pins all three original Actions ZIP files, split into 42 binary Git blobs. [reassemble.py](reassemble.py) verifies each part's length, SHA-256, and Git blob identity before reconstructing each exact original ZIP. Its output is a byte-restoration receipt only. It does not install cache files, alter a ledger, or infer mathematical acceptance.

The `--output` argument selects a separate output directory. The optional `--only` argument selects `accepted`, `closure`, or `evidence`. [RESTORE_CHECK.json](RESTORE_CHECK.json) records the successful restoration test of all three original ZIP hashes.

The compact accepted archive contains all 50 selected outputs and their actual serialized ledger. The same-run full-closure archive contains all 87 source/output modules. That full-closure artifact keeps its original **UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS** label because it was packaged before the separate acceptance step. Its selected50 bytes match the later accepted compact archive; its label has not been rewritten.

[receipts/verification.json](receipts/verification.json) records the unchanged official canonical verifier. [receipts/cache-binding.json](receipts/cache-binding.json) preserves original accepted-object costs, prior failed-attempt same-object costs, and current costs. [actual-ledger.json](actual-ledger.json) is the original serialized file, copied byte-for-byte. All50 selected accepted keys match the actual objects, traces, and this ledger.

Seven unselected baseline modules lack a matching entry in that serialized ledger. Their objects are preserved without adding ledger entries. Any future reuse must retain their independently authenticated prior acceptance evidence; this checkpoint does not claim that all87 objects have matching serialized keys.

[evidence/INTAKE.json](evidence/INTAKE.json), [evidence/audit_intake.py](evidence/audit_intake.py), and [all87-object-keys.json](all87-object-keys.json) preserve the independent byte/key audit. The audit performed no compiler, checker, cache installation, or ledger mutation.

The final generated canonical Markdown reports were not included in the original uploaded artifacts. Their publication must be regenerated from the authenticated result and original sources, with that provenance recorded explicitly.

These theorems restrict actual original W20 cap rows. They do not establish a returning cap witness or resolve P196.
