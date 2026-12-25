# Independent6701 actual SourceCentre literal-binding review

Verdict: PASS. All18 bounded checks pass. No code body or validation rule changed.

| File | Guarded predecessor | Actual-producer-bound version | Bound bytes |
|---|---|---|---:|
| Intake | fdc7fd4b6629ab952b826e8fd4c2b547ee02d742 | c2a1166d9ab1b81db199e9296a806b4170ce1699 | 267405 |
| Manifest | eb49b8d9267971e9cb139434897e14d2587d9db6 | d4d14aee1f2f3cfdcd9b861a7af2ee09d5d39570 | 18799 |

Exactly28 null leaves in SOURCE_CENTRE_PRODUCER are replaced with original actual success metadata, plus the single inherited SOURCE_CENTRE_BLOBS source literal. These are29 changed lines; all82 def bodies including main are byte-identical. Reversing those exact29 replacements recovers the entire guarded intake byte-for-byte. The manifest has exactly21 leaf replacements including its new self-pin; the exact inverse recovers the guarded manifest byte-for-byte. Fresh target sources, imports,3/3/4 scope,42/294/295 closure,31 owner pins, support helper, five absent import keys and all control bodies remain unchanged. Fresh baseline is still null and guarded.

Original authority is the actual SourceCentre candidate5084c6f907c30b0d79ef2c6bea00fac6945d25be at baselineeeb5a5687be4c4918eafb7875b7ea2d7ca703ec0,run51732168456/job159923525550. Independent actual25-check reviewccb9da967db622126e3049fd8c0b19ee477027bb, rawlogbb437fe6fa4354940a2929206eae389ec22387d2, original collector pin recordc28bc796cb630ef9c565529e5fa011c833ef5894 and terminalmetadatad6654e5a9b88659beb380d1b81ce6111aac9eb8b are the authorities used here. Semantic decoded acceptance8608aff94adea61028165a86f796a2288fb0ff1d is used only for semantic comparisons; the raw original acceptance checksum comes from the exact collector record.

## Exact original producer metadata

```json
{
  "tag": "source_centre",
  "id": 17828091123,
  "run_id": 51732168456,
  "run_attempt": 1,
  "name": "serotine90-seven-eight-source-centre-evidence-51732168456-1",
  "source_commit": "5084c6f907c30b0d79ef2c6bea00fac6945d25be",
  "base_commit": "eeb5a5687be4c4918eafb7875b7ea2d7ca703ec0",
  "zip_bytes": 440508285,
  "sha256": "7aee08015d525cd22166de7c1eabfadf856f08cf2515774ba4642f7c61339ec7",
  "binding_count": 6860,
  "binding_pin": {
    "bytes": 1842156,
    "sha256": "0d00e6b32f19f2c0675ddf83b4cf822e135cad996247555495e844893a9b1b5d"
  },
  "report_pin": {
    "bytes": 811279,
    "sha256": "38affc941a6aa5d4472c3dbe93e016dc8b33050c840c89ab629a2f537e29965d"
  },
  "acceptance_pin": {
    "bytes": 47452,
    "sha256": "499d1f8dc35924bb521fdfce99ceee774f8288dc0424bec0fb92eee7adcf654f"
  },
  "ledger_pin": {
    "bytes": 3975,
    "sha256": "d331f6220e5f2ce052f8fec89d18f378e5b8e751cb327fff2e4def5eb5835918"
  },
  "source_git_blobs": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": "2f7c8c3c6a5d8f9faaf0ae592087d4100cad7898"
  },
  "accepted_replay_keys": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": "331fa222ab3f513c38d37a877b03ed87a093fda855fe64cc37296f93b8e8cd5e"
  },
  "expected_fresh_modules": 1,
  "expected_fresh_replays": 1,
  "expected_audited_endpoints": 3
}
```

## Seven actual producer wrapper pins

All seven were compared to the immutable files read at the actual accepted candidate:

```json
{
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/restore_inputs.py": "5f08ab61a37cb9a5de2e2b334edbc1022b80ceb7",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/preflight.py": "0724453f032a49841c764eea6a57b8e06b5aaaef",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/check_result.py": "266f84efd925c8e11c859ceeab65f3f1860b8ac7",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/collect_evidence.py": "09f5ebe2d49027a1e627f7c648ba76eb7f7606a6",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/candidate-inputs.json": "079bc3ee7b86fc92bfc29a10245a16f031fb443f",
  ".github/workflows/research-serotine90-seven-eight-source-centre.yml": "8df67c06d6dc5a0e41b145b8c3919033cb2d310c",
  "lean/registry.d/Actual196ZeroGapSevenEightSourceCentre.json": "518a14ad83c02fd5e272e054489fa72465af8a70"
}
```

The accepted source is2f7c8c3c6a5d8f9faaf0ae592087d4100cad7898 and its original first-replay key is331fa222ab3f513c38d37a877b03ed87a093fda855fe64cc37296f93b8e8cd5e. The raw original3975-byte ledger is preserved. Original SourceCentre producer scope stays1/1/3; the fresh6701 scope stays3/3/4. No original key is synthesized into a ledger union.

## Checks

| Check | Result |
|---|---|
| all82_bodies_unchanged | PASS |
| full_intake_reverse_exact | PASS |
| exact28_original_null_leaves | PASS |
| one_inherited_source_literal | PASS |
| actual_commit_base | PASS |
| actual_artifact_transport | PASS |
| actual_binding_count | PASS |
| all4_raw_receipt_pins_exact | PASS |
| accepted_source_and_key | PASS |
| all7_actual_wrapper_pins_exact | PASS |
| original_producer_scope_1_1_3 | PASS |
| manifest_donor_matches | PASS |
| base_still_guarded | PASS |
| exact42_bound_keys | PASS |
| manifest_selfpin | PASS |
| fresh3_3_4_unchanged | PASS |
| full_manifest_inverse | PASS |
| exact21_manifest_changes | PASS |

## Exact replacement inventory

```json
{
  "producer_leaves": [
    {
      "path": [
        "metadata",
        "id"
      ],
      "before": null,
      "after": 17828091123
    },
    {
      "path": [
        "metadata",
        "run_id"
      ],
      "before": null,
      "after": 51732168456
    },
    {
      "path": [
        "metadata",
        "run_attempt"
      ],
      "before": null,
      "after": 1
    },
    {
      "path": [
        "metadata",
        "name"
      ],
      "before": null,
      "after": "serotine90-seven-eight-source-centre-evidence-51732168456-1"
    },
    {
      "path": [
        "metadata",
        "source_commit"
      ],
      "before": null,
      "after": "5084c6f907c30b0d79ef2c6bea00fac6945d25be"
    },
    {
      "path": [
        "metadata",
        "base_commit"
      ],
      "before": null,
      "after": "eeb5a5687be4c4918eafb7875b7ea2d7ca703ec0"
    },
    {
      "path": [
        "metadata",
        "zip_bytes"
      ],
      "before": null,
      "after": 440508285
    },
    {
      "path": [
        "metadata",
        "sha256"
      ],
      "before": null,
      "after": "7aee08015d525cd22166de7c1eabfadf856f08cf2515774ba4642f7c61339ec7"
    },
    {
      "path": [
        "metadata",
        "binding_count"
      ],
      "before": null,
      "after": 6860
    },
    {
      "path": [
        "metadata",
        "binding_pin",
        "bytes"
      ],
      "before": null,
      "after": 1842156
    },
    {
      "path": [
        "metadata",
        "binding_pin",
        "sha256"
      ],
      "before": null,
      "after": "0d00e6b32f19f2c0675ddf83b4cf822e135cad996247555495e844893a9b1b5d"
    },
    {
      "path": [
        "metadata",
        "report_pin",
        "bytes"
      ],
      "before": null,
      "after": 811279
    },
    {
      "path": [
        "metadata",
        "report_pin",
        "sha256"
      ],
      "before": null,
      "after": "38affc941a6aa5d4472c3dbe93e016dc8b33050c840c89ab629a2f537e29965d"
    },
    {
      "path": [
        "metadata",
        "acceptance_pin",
        "bytes"
      ],
      "before": null,
      "after": 47452
    },
    {
      "path": [
        "metadata",
        "acceptance_pin",
        "sha256"
      ],
      "before": null,
      "after": "499d1f8dc35924bb521fdfce99ceee774f8288dc0424bec0fb92eee7adcf654f"
    },
    {
      "path": [
        "metadata",
        "ledger_pin",
        "bytes"
      ],
      "before": null,
      "after": 3975
    },
    {
      "path": [
        "metadata",
        "ledger_pin",
        "sha256"
      ],
      "before": null,
      "after": "d331f6220e5f2ce052f8fec89d18f378e5b8e751cb327fff2e4def5eb5835918"
    },
    {
      "path": [
        "metadata",
        "source_git_blobs",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre"
      ],
      "before": null,
      "after": "2f7c8c3c6a5d8f9faaf0ae592087d4100cad7898"
    },
    {
      "path": [
        "metadata",
        "accepted_replay_keys",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre"
      ],
      "before": null,
      "after": "331fa222ab3f513c38d37a877b03ed87a093fda855fe64cc37296f93b8e8cd5e"
    },
    {
      "path": [
        "blobs",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre"
      ],
      "before": null,
      "after": "2f7c8c3c6a5d8f9faaf0ae592087d4100cad7898"
    },
    {
      "path": [
        "keys",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre"
      ],
      "before": null,
      "after": "331fa222ab3f513c38d37a877b03ed87a093fda855fe64cc37296f93b8e8cd5e"
    },
    {
      "path": [
        "fixed_files",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/restore_inputs.py"
      ],
      "before": null,
      "after": "5f08ab61a37cb9a5de2e2b334edbc1022b80ceb7"
    },
    {
      "path": [
        "fixed_files",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/preflight.py"
      ],
      "before": null,
      "after": "0724453f032a49841c764eea6a57b8e06b5aaaef"
    },
    {
      "path": [
        "fixed_files",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/check_result.py"
      ],
      "before": null,
      "after": "266f84efd925c8e11c859ceeab65f3f1860b8ac7"
    },
    {
      "path": [
        "fixed_files",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/collect_evidence.py"
      ],
      "before": null,
      "after": "09f5ebe2d49027a1e627f7c648ba76eb7f7606a6"
    },
    {
      "path": [
        "fixed_files",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/candidate-inputs.json"
      ],
      "before": null,
      "after": "079bc3ee7b86fc92bfc29a10245a16f031fb443f"
    },
    {
      "path": [
        "fixed_files",
        ".github/workflows/research-serotine90-seven-eight-source-centre.yml"
      ],
      "before": null,
      "after": "8df67c06d6dc5a0e41b145b8c3919033cb2d310c"
    },
    {
      "path": [
        "fixed_files",
        "lean/registry.d/Actual196ZeroGapSevenEightSourceCentre.json"
      ],
      "before": null,
      "after": "518a14ad83c02fd5e272e054489fa72465af8a70"
    }
  ],
  "inherited_source_line": {
    "line": 2858,
    "before": "SOURCE_CENTRE_BLOBS = {SOURCE_CENTRE: None}",
    "after": "SOURCE_CENTRE_BLOBS = {SOURCE_CENTRE: \"2f7c8c3c6a5d8f9faaf0ae592087d4100cad7898\"}"
  },
  "manifest_leaves": [
    {
      "path": [
        "accepted_dependencies",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre"
      ],
      "before": null,
      "after": "331fa222ab3f513c38d37a877b03ed87a093fda855fe64cc37296f93b8e8cd5e"
    },
    {
      "path": [
        "donors",
        "0",
        "id"
      ],
      "before": null,
      "after": 17828091123
    },
    {
      "path": [
        "donors",
        "0",
        "run_id"
      ],
      "before": null,
      "after": 51732168456
    },
    {
      "path": [
        "donors",
        "0",
        "run_attempt"
      ],
      "before": null,
      "after": 1
    },
    {
      "path": [
        "donors",
        "0",
        "name"
      ],
      "before": null,
      "after": "serotine90-seven-eight-source-centre-evidence-51732168456-1"
    },
    {
      "path": [
        "donors",
        "0",
        "source_commit"
      ],
      "before": null,
      "after": "5084c6f907c30b0d79ef2c6bea00fac6945d25be"
    },
    {
      "path": [
        "donors",
        "0",
        "base_commit"
      ],
      "before": null,
      "after": "eeb5a5687be4c4918eafb7875b7ea2d7ca703ec0"
    },
    {
      "path": [
        "donors",
        "0",
        "zip_bytes"
      ],
      "before": null,
      "after": 440508285
    },
    {
      "path": [
        "donors",
        "0",
        "sha256"
      ],
      "before": null,
      "after": "7aee08015d525cd22166de7c1eabfadf856f08cf2515774ba4642f7c61339ec7"
    },
    {
      "path": [
        "donors",
        "0",
        "binding_count"
      ],
      "before": null,
      "after": 6860
    },
    {
      "path": [
        "donors",
        "0",
        "binding_pin",
        "bytes"
      ],
      "before": null,
      "after": 1842156
    },
    {
      "path": [
        "donors",
        "0",
        "binding_pin",
        "sha256"
      ],
      "before": null,
      "after": "0d00e6b32f19f2c0675ddf83b4cf822e135cad996247555495e844893a9b1b5d"
    },
    {
      "path": [
        "donors",
        "0",
        "report_pin",
        "bytes"
      ],
      "before": null,
      "after": 811279
    },
    {
      "path": [
        "donors",
        "0",
        "report_pin",
        "sha256"
      ],
      "before": null,
      "after": "38affc941a6aa5d4472c3dbe93e016dc8b33050c840c89ab629a2f537e29965d"
    },
    {
      "path": [
        "donors",
        "0",
        "acceptance_pin",
        "bytes"
      ],
      "before": null,
      "after": 47452
    },
    {
      "path": [
        "donors",
        "0",
        "acceptance_pin",
        "sha256"
      ],
      "before": null,
      "after": "499d1f8dc35924bb521fdfce99ceee774f8288dc0424bec0fb92eee7adcf654f"
    },
    {
      "path": [
        "donors",
        "0",
        "ledger_pin",
        "bytes"
      ],
      "before": null,
      "after": 3975
    },
    {
      "path": [
        "donors",
        "0",
        "ledger_pin",
        "sha256"
      ],
      "before": null,
      "after": "d331f6220e5f2ce052f8fec89d18f378e5b8e751cb327fff2e4def5eb5835918"
    },
    {
      "path": [
        "donors",
        "0",
        "source_git_blobs",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre"
      ],
      "before": null,
      "after": "2f7c8c3c6a5d8f9faaf0ae592087d4100cad7898"
    },
    {
      "path": [
        "donors",
        "0",
        "accepted_replay_keys",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre"
      ],
      "before": null,
      "after": "331fa222ab3f513c38d37a877b03ed87a093fda855fe64cc37296f93b8e8cd5e"
    },
    {
      "path": [
        "restorer_source_git_blob"
      ],
      "before": "fdc7fd4b6629ab952b826e8fd4c2b547ee02d742",
      "after": "c2a1166d9ab1b81db199e9296a806b4170ce1699"
    }
  ]
}
```

This bounded review writes only its durable Git blob. It performs zero native proof work, payload downloads/exports, ref/tree changes or duplicate original verification. It does not set the fresh baseline or activate the three new modules. Companion PASS139d419df295fdb8dd62c8175a8719eba3eeb448 and original intake PASS53abf36228e38c7c3e0019bcf23886062b959b87 remain applicable. P196 remains unresolved.
