## Neutral-nine RIGHT5: declared811-root query completed; Lean certificate draft preserved

Each declared root failed an original physical edge within the first12 checks. No right-cap candidate was found. The query ran once, with an append-only journal; no old solver or compiler was restarted. The30-module Lean draft reuses the actual RIGHT collar inlet, proves the root-filter coverage, 和 splits kernel rejection into26 leaves of at most32 roots. These drafts are UNCOMPILED, so this record does not assert a width-five theorem or width-six lower bound.

The complete sources, input, actual result 和 journal are preserved at commit `056d12efff02a5649750ae564fbc2c6fc905fa18` under `research/checkpoints/13b-neutral-right-five/`. The two gzip files reproduce the exact plain JSON/JSONL bytes identified below; use the file API with encoding=base64 for recovery.

```json
{
  "status": "QUERY_PRESERVED_LEAN_DRAFT_PENDING_COMPILATION",
  "commit": "056d12efff02a5649750ae564fbc2c6fc905fa18",
  "source_manifest_sha256": "06ea16406ee181c333a395141921dd6cb9b2370f7cea6fc95c5aa94f29fa6b01",
  "summary": {
    "schema": "neutral-right-width5-query-v1",
    "status": "COMPUTATIONAL_ONLY_PENDING_LEAN",
    "input_sha256": "54a54b9b28837cae3281b9208572dca1bca2936bf3ef62a591bc40cc8d18c1cb",
    "source_sha256": "94566e49ffd317c9ce50c68cc8f8a27fa11f28c4f59210fd2b557577f9f01ea7",
    "frame_canonical_sha256": "a1fda19692e38514a421866b381e645b0a08f72bcee1610cf9111dcc7fd23aaa",
    "completed_roots": 811,
    "declared_roots": 811,
    "resumed_from_completed": 0,
    "journal_sha256": "b61589c8f2b4c1d625bbd5a11848788e428fc1ab0bf71e37ab9130d55a0d0989",
    "histogram": {
      "2": 119,
      "3": 124,
      "4": 422,
      "5": 23,
      "6": 92,
      "7": 19,
      "8": 5,
      "10": 6,
      "11": 1
    },
    "seconds_this_run": 0.14316757500637323,
    "P196_verdict": "UNRESOLVED",
    "mathematical_exclusion_claimed": false,
    "native_solver_or_compiler_started": false,
    "lean_draft_manifest_sha256": "06ea16406ee181c333a395141921dd6cb9b2370f7cea6fc95c5aa94f29fa6b01",
    "proof_status": "UNCOMPILED; no mathematical width exclusion claimed",
    "source_claim": 8036944304,
    "compressed_payloads": [
      {
        "path": "research/checkpoints/13b-neutral-right-five/query/result.json.gz",
        "sha256": "c4fb56609ff377aaad1d77ed55c43055b3fcc0ef46277ea43db0ae4fd330eeee",
        "uncompressed_sha256": "256a00b1681d29692e74ba73643dd7dfa93ecef7f97257a5a6ede256353d0547",
        "bytes": 33944,
        "uncompressed_bytes": 734007
      },
      {
        "path": "research/checkpoints/13b-neutral-right-five/query/roots.jsonl.gz",
        "sha256": "ff3fab185cd45b634cce03787d643d759712a3cf33e0fb4917fa619c5d3ceac9",
        "uncompressed_sha256": "b61589c8f2b4c1d625bbd5a11848788e428fc1ab0bf71e37ab9130d55a0d0989",
        "bytes": 33351,
        "uncompressed_bytes": 733271
      }
    ]
  },
  "critical_source_readbacks": "Four UTF-8 source/manifest/summary hashes verified before the generic fetch rejected binary content.",
  "actual_binary_readbacks": "PASS: fetch_file encoding=base64 exactly matches both uploaded gzip files.",
  "compiler_launched": false,
  "mathematical_exclusion_claimed": false,
  "P196_verdict": "UNRESOLVED"
}
```

