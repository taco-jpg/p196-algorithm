# Current P196 continuation checkpoint — 2026-12-24 11:21 UTC

P196 remains UNDECIDED. This is the current authoritative root checkpoint; old states remain in Git history and all actual source files remain in this tree. No accepted theorem is to be re-proved without a concrete specification issue. An active owner must be consulted before changing its branch or query.

```json
{
  "captured_utc": "2026-12-24T11:21:00Z",
  "p196": "UNDECIDED",
  "host": "OFFLINE; no root local compiler or native search",
  "main": "40851a9c3ef23e775739a109646ff48a26d58b90",
  "outer49": {
    "status": "VERIFIED_MAIN",
    "main": "40851a9c3ef23e775739a109646ff48a26d58b90",
    "source": "aaab426de4f383290b624764ef166af89de76c98",
    "receipt": "cc760e060228f5e24a70ed529f7098fd2b67f00a",
    "run": 51571293540,
    "fresh_replays": 2,
    "audits": 2,
    "integration_source": "2973ccb1ded30dd938093a17dc1cd817b947bfd2",
    "integration_run": 51573417469,
    "reused_keys": 2,
    "repeated_fresh": 0,
    "statement": "Original capsB, width>=3, k:Fin3 implies actual row49+80*k take3 !=[10,6,2].",
    "finite_endpoint": "W20ScalarT240.OuterThird49.no_third_two_eight_edges",
    "actual_endpoint": "W20ScalarT240.OuterThird49.caps_phase49_prefix_ne_10_6_2",
    "comment": 8030298764,
    "review": "c9497b9613c4c7485d85184475becb2e2d4e6781",
    "failed_predecessor": "f6e9f9dd422b0af09cf943c431167780a151b135 / run51570255011 OOM; full log retained. No policy relaxation."
  },
  "outer51": {
    "status": "VERIFIED_MAIN",
    "main": "dd106cd8c8873e38494b5f844541bc37a31ba803",
    "source": "721f187bbdb3cd23337a328bdb2890904f0b407d",
    "run": 51566307244,
    "endpoint": "W20ScalarT240.OuterThird51.caps_outer_third_ne_nine",
    "scope": "Original capsB width>=3, actual OUTER column2 at51/131/211 !=9.",
    "comment": 8029230318
  },
  "outer53": {
    "status": "COMPLETE_FINITE_DRAFT_ACTUAL_CONSUMER_IN_PROGRESS_NO_ACCEPTANCE",
    "owner": "root plus constructive actual-consumer draft",
    "claim": 8030977999,
    "scope": "Original capsB width>=2, actual outer second at53/133/213 in{10,14}",
    "prefix_lengths": [
      2,
      2,
      2,
      2,
      1
    ],
    "unique_counts": [
      19,
      19,
      20,
      16,
      2
    ],
    "attempts_per_lap": 148,
    "relaxed_witnesses": [
      {
        "y": 10,
        "words": [
          [
            12,
            10
          ],
          [
            5,
            1
          ],
          [
            7,
            6
          ],
          [
            14,
            12
          ],
          [
            8
          ]
        ],
        "carries": [
          0,
          0,
          0,
          0
        ]
      },
      {
        "y": 14,
        "words": [
          [
            12,
            14
          ],
          [
            5,
            10
          ],
          [
            7,
            6
          ],
          [
            14,
            12
          ],
          [
            8
          ]
        ],
        "carries": [
          1,
          0,
          0,
          0
        ]
      }
    ],
    "saved_directory": "research/checkpoints/4363-outer-second53",
    "finite_endpoint": "W20ScalarT240.OuterSecond53.second_domain_four_edges",
    "planned_actual_endpoint": "W20ScalarT240.OuterSecond53.caps_second_domain",
    "gate": "Not yet activated. Combine with reviewed adjacent57 once consumer ready. Unchanged verifier/8GiB/1200s."
  },
  "outer57": {
    "status": "SOURCE_DRAFT_NO_GATE",
    "owner": "scheduled4363 continuation authored; root accepts combined-gate ownership; route reviews",
    "source": "e659856c863e058c05c4670d3aeaad9031c293d9",
    "checkpoint": "5e10d26d126e7c19fb3a3a5d639d77859c4428a0",
    "blob": "84d9fe2c786cc516de00424de6c629d6e09249f4",
    "comment": 8031041149,
    "scope": "Original capsB width>=2, actual outer second at57/137/217 in{2,7,9}",
    "endpoint": "W20ScalarT240.OuterSecond57.caps_outer_second57",
    "no_query": "One172-transition-per-lap diagnostic saved; do not repeat."
  },
  "fifth": {
    "status": "FULL_MATH_ALREADY_ACCEPTED_ARTIFACT_RECOVERY_AND_MAIN_INTEGRATION_ACTIVE",
    "owner": "orbit_research",
    "branch": "research/4363-t240-fifth-domains",
    "original_source": "234593c4c7680d431285ab55ec7b127e7001437c",
    "original_receipt": "6f376b9dd996f56507cf3276f58065e30a66a221",
    "original_run": 51559298106,
    "fresh_replays": 16,
    "audits": 31,
    "exports": [
      2067,
      469,
      120,
      10659
    ],
    "recovery_source": "f5629913ecab64b09438c3a85ce2430f408286c9",
    "recovery_run": 51569970356,
    "recovery_job": 159385989956,
    "recovery_last_observed": "All16 builds PASS; official replay active. Exact accepted source bytes unchanged.",
    "build_object_artifact": 17762128052,
    "object_archive_bytes": 2443833,
    "object_archive_zip_sha256": "4e99f9f2cabcbc21e4fa924fd8916070f54dbc50d926f4c87687271c0e427dab",
    "comment": 8027366115
  },
  "native": {
    "status": "SINGLE_GENERATION3_ACTIVE; latest durable receipt LOADED_BEFORE_SEARCH",
    "owner": "constructive_research",
    "source": "fa3d56f590df2f90078dd4e1c35c735a30186c4e",
    "run": 51567716016,
    "job": 159378421692,
    "checkpoint": "e6d87a66776af06c4f753b5292228abc22240caf",
    "path": "research/checkpoints/4363-w20-cloud-progress/runs/51567716016-1/checkpoint-00001",
    "old_generation2_checkpoint": "bf19ab69c8a73463b94289b2e70c0fe5f292a5ca",
    "old_proof_records": 9392773,
    "old_proof_raw_bytes": 1904119079,
    "old_proof_raw_sha256": "cd5693b7036cc9afe8bc6c9b16dd603ec551d831b84508f6fef48a3a0dd183b5",
    "old_proof_gzip_bytes": 503909093,
    "old_proof_gzip_sha256": "732aa96db7c23bd91677ad22799c0a5e9cbd65629ab5363f11373193163e4c05",
    "old_proof_parts": 168,
    "rup": {
      "status": "PASS",
      "records": 9392773,
      "validated_additions": 5067306,
      "ignored_deletions": 4325467,
      "solve_calls": 0,
      "decisions": 0,
      "seconds": 1488.578,
      "peak_rss_kib": 1126268,
      "addition_bytes": 982556793,
      "addition_sha256": "68a65b6ce5e5c6a637a388257d1fb717506503107130be719328c16fb585b109",
      "receipt_sha256": "36d60779d4a039bbf9f7a21666d2daa160305c8b601619a62d74c64092f142cc"
    },
    "new_base": {
      "clauses": 6839555,
      "variables": 306606,
      "raw_sha256": "163a1cb51855b5fe02dd7426e98cfa9107737f83a77b1959518549daec022afb",
      "gzip_sha256": "7904c98f9f2ef28807761aeb96e724e832db00e0ee01f05d03a60cb5113a4039"
    },
    "loaded_all_clauses": true,
    "loading_conflict": false,
    "loaded_attempts": 0,
    "search_step_started_utc": "2026-12-24T11:06:30Z",
    "input": "Original CNF plus validated old additions plus Fourth1240 ONLY. Fifth360/outer/mass NOT activated.",
    "capture_seconds": 300,
    "publish_seconds": 900,
    "raw_proof_limit_bytes": 2147483648,
    "comment": 8026128399,
    "no_candidate_or_verdict": true
  },
  "payloads": {
    "fourth": {
      "status": "ACTIVE_GENERATION3",
      "source": "e8e2a3e649f5b9c587283009d7cb2e11abc2bdec",
      "clauses": 1240,
      "bytes": 45729,
      "sha256": "79dae1c8c995cccbfb1a27b18471dc7f25268f27d9575816037560d0550891ef"
    },
    "fifth": {
      "status": "MATERIALIZED_REVIEWED_INACTIVE",
      "source": "c5eb4a9eadf43c89c3b5fb473303cf94f0878329",
      "clauses": 360,
      "bytes": 14575,
      "sha256": "5f89c2758437d6eb4236240525038c72d2c9a2eaabfbc302f231d03508faf913",
      "review": "4765bd3213f5e4baa6176d3a93be3028e096f717",
      "extra_variables": 0
    },
    "comment": 8028316981
  },
  "coordination": {
    "external494839": "Owns phase49 global third2 projection and downstream backward filtering45..53 using accepted Outer53 once available. Reuse existing retained tables, no new full census.",
    "handoff_comments": [
      8028717352,
      8031060108
    ],
    "main_publication_rule": "Read fresh main, graft only intended new paths, regenerate all14 current catalogs, unchanged verification, references/checkpoints/preservation; nonforce expected-head."
  },
  "foundations": {
    "fourth_main": "ea9e7f0847c2bcb7d2a96fc129c85890b084a721",
    "acceptance_main": "fb4abfdf4e63f6650a273a033c53ba3655593bf0",
    "sparse_fifth_main": "03e9672dab81b6b96ac915f581808584516de6e3",
    "assembly_main": "4901050eb671f0c420a08b306067d17a4a545f8f",
    "assembly_scope": "Any original closed cap implies some positive decimal Lychrel number. Not specifically196. No cap found."
  },
  "history": {
    "previous_checkpoint": "ecd571beaa56ca62c74727bb460ee3b8657857b3",
    "full_prior_state": "research/checkpoints/4363-t240-third-column/CHECKPOINT.md at that commit",
    "original_native_input_archive": "78cd3c9cd9c5133d743ef1934547c9212242af65",
    "no_repetition": [
      "Frozen35434 Row239 masks",
      "Fourth/Fifth exact240 support census",
      "Fifth transfer T^3..T^20 full relation",
      "83d7788b seven-cut zero-gain control",
      "phase45 generic merger already TripleWitness"
    ]
  },
  "resume": "Collect active-owner receipts before changing their branches. Finish Outer53 actual consumer, review Outer57, execute ONE canonical gate then main reconcile. Preserve failed exact source/logs. Continue mathematical consequences without claiming cap or P196 verdict."
}
```
