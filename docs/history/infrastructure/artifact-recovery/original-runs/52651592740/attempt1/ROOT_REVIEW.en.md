# English reading of the original recovery review

This is a reading copy of the [exact original ROOT_REVIEW.json](frozen-original/research/checkpoints/494839-native43-readonly-recovery/ROOT_REVIEW.json). It does not issue a current review, grant or execution result. The original source remains byte-identical.

Original Git blob: `c3813183253f7d549b0e562f8ba063d8144d4af5`. Original SHA-256: `e685809576fe2fe75798372e4570d3bce4c77ce194597cba55b806feea08608a`. Original bytes: 1329.

The complete original JSON is reproduced below with only the two conjunction phrases in checks[2] and checks[6] translated into English. All identities, statuses, assertions, arrays and other values are preserved as historical statements.

```json
{
  "schema": "P196_ROOT_READONLY_EVIDENCE_RECOVERY_REVIEW_V1",
  "status": "ROOT_REVIEW_CLOSED",
  "script": {
    "git_blob": "f35c2b0279ab25e52723d731fe33d9957ea943b6",
    "bytes": 26964,
    "sha256": "0bed81eda0cc5090d78f95d60bd7dbebb916e2cd7444e821325585b7da6083b1"
  },
  "workflow": {
    "git_blob": "03585a597cf7881b6079005059b660c689151d5d",
    "bytes": 1195,
    "sha256": "1869b82545e95d608a7b7761c1f5c771152f4344e82dab09a17c9a6341552097"
  },
  "scope": "Authenticated Original43 byte recovery only; no compiler, provider replay, original rerun or mathematical acceptance.",
  "checks": [
    "Exact native run/job/head/artifact/ZIP byte identities.",
    "Four fixed read-only GET endpoints; cross-origin authorization removed.",
    "Separate main-only workflow, exact stage parent and activation-only changed path.",
    "Bounded safe ZIP extraction, full original ZIP/files retained including hidden files.",
    "Only local read-only Git subprocesses; no downloaded source executed.",
    "Complete original-file index; metadata-first then exact whole-file/range byte bindings.",
    "2.75MB stdout limit and 1MB per-range limit; original compiler limits unchanged."
  ],
  "peer_index": "4357f9ed59c37ac47c0f7ea92840061f24c9d993",
  "findings": [],
  "compiler_invocations": 0,
  "native43_reentry": false
}
```

The [provenance map](ORIGIN_MAP.json) binds this complete reading to the original and the exact two-field correspondence. The original source's recorded review scope is preserved; this reading does not verify the underlying original review or recovery outcome.
