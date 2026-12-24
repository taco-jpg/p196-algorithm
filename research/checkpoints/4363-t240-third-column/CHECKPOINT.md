# Current P196 continuation checkpoint — 2026-12-24 11:36 UTC

P196 remains UNDECIDED. This current state supersedes older live statuses; complete earlier files and states remain in Git history. Actual new computation is adjacent in4363-joint-prefix53; actual pending Lean source/gate is pinned at89a0. Do not recreate saved work or mutate another active owner's branch/query.

```json
{
  "captured_utc": "2026-12-24T11:36:00Z",
  "p196": "UNDECIDED",
  "host": "ONLINE read-only probe,221MiB free; no root local compiler/search",
  "main": "120654292790a5aa424a0a1052594cfe6ac83430",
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
    "status": "SOLE_CANONICAL_GATE_ACTIVE_NOT_ACCEPTED",
    "source": "89a0f53400543133afba7b4dc679cf3592083790",
    "tree": "3dff707c6c7b8b3ad6e76c630fd853c837f52100",
    "run": 51576352459,
    "branch": "research/4363-outer-second53",
    "modules": 3,
    "endpoints": 9,
    "review": "e71b9e6908b5ac702434f2b6a798d4227b690b2f",
    "claim": 8030977999,
    "scope": "Original capsB width>=2, independentk:Fin3; actualsecond53 in{10,14}; jointactual55carry0, actual53(second,inlet)=(10,0)or(14,1), actual55prefix[7,6], actual56prefix[14,12].",
    "endpoint": "W20ScalarT240.OuterSecond53.caps_second_trace",
    "projection": "W20ScalarT240.OuterSecond53.caps_second_domain",
    "finite": "trace_domain_four_edges,second_domain_four_edges,middle_prefixes_four_edges,two_relaxed_witnesses",
    "carry_control": "54 and56 inlets independently FREE; rejected c1=c2=c3=0 draft and counterexample saved, no falseclause emitted.",
    "budget": "3serial1200s/8GiB builds, then unchanged canonicalverifier with stricter1200s TOTAL hardbound; sameobjectofficialreplay/standardaxioms stillrequired",
    "diagnostic": "19,19,20,16,2 prefixes /148attempts peroffset, runonce",
    "applicability": "Original frozen model already contains all53..57unarydomains, so no new unary pruning is claimed."
  },
  "outer57": {
    "status": "IN_SAME_ACTIVE89a0_GATE_NOT_ACCEPTED",
    "owner": "scheduled4363 continuation authored; root accepts combined-gate ownership; route reviews",
    "source": "e659856c863e058c05c4670d3aeaad9031c293d9",
    "checkpoint": "5e10d26d126e7c19fb3a3a5d639d77859c4428a0",
    "blob": "84d9fe2c786cc516de00424de6c629d6e09249f4",
    "comment": 8031041149,
    "scope": "Original capsB width>=2, actual outer second at57/137/217 in{2,7,9}",
    "endpoint": "W20ScalarT240.OuterSecond57.caps_outer_second57",
    "no_query": "One172-transition-per-lap diagnostic saved; do not repeat.",
    "run": 51576352459,
    "review": "ad0c3930c749ee333cf558ce1a8a5deae7333bd8"
  },
  "fifth": {
    "status": "RECOVERY_COMPLETE_IDENTICAL_ACCEPTED_KEYS_MAIN_RECONCILIATION_ACTIVE",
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
    "recovery_last_observed": "f562 gateFULLSUCCESS16fresh recoveryreplays31audits, ALL16keys exactlyequaloriginal234; no new mathematical result credit.",
    "build_object_artifact": 17762128052,
    "object_archive_bytes": 2443833,
    "object_archive_zip_sha256": "4e99f9f2cabcbc21e4fa924fd8916070f54dbc50d926f4c87687271c0e427dab",
    "comment": 8027366115,
    "accepted_archive": {
      "commit": "ae18dc291259dee5574c06f7ed70874016097d31",
      "path": "reports/research/W20ScalarT240FifthDomains/accepted-objects.zip",
      "bytes": 2849904,
      "sha256": "49a10f215adaa2e5f48c7f6583014ba99a4538a7fe2ac89e2e4c9ee703f33161"
    },
    "integration": {
      "source": "a560131ce92ceb8b4218f28a5d7495d44d3cbfcf",
      "run": 51575594110,
      "job": 159404717884,
      "status": "Lean16reuse0fresh31audits+exports+catalogs+referencesPASS; inheritedActual196PositiveSampleProvenance manifest unsupported schema blocked audit_checkpoints. Orbit repairing accurate metadata with source hashes, without changing auditor/verifier.",
      "previous_complete_gate": "eb86dcf3/run51575001692/receipt910175f6",
      "owner": "orbit_research"
    }
  },
  "native": {
    "status": "SINGLE_GENERATION3_RUNNING_UNKNOWN",
    "owner": "constructive_research",
    "source": "fa3d56f590df2f90078dd4e1c35c735a30186c4e",
    "run": 51567716016,
    "job": 159378421692,
    "checkpoint": "9cadc61fe7d96b5a97c4a65c2a240874d80adeb2",
    "path": "research/checkpoints/4363-w20-cloud-progress/runs/51567716016-1/checkpoint-00002",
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
    "no_candidate_or_verdict": true,
    "initial_checkpoint": "e6d87a66776af06c4f753b5292228abc22240caf",
    "latest_native_snapshot": {
      "answer": "UNKNOWN",
      "state": "RUNNING",
      "same_instance": true,
      "slices": 105,
      "conflicts": 2171168,
      "decisions": 4530982,
      "propagations": 1363551230,
      "records": 4440386,
      "raw_bytes": 1287147244,
      "raw_sha256": "3ea9372190d82f05bfe0c51e881eee9de8c8fc5e87ae2c1ae8ec33e3bdad359e",
      "gzip_bytes": 328734295,
      "gzip_sha256": "9947b49fcc356502c4f68b63764af5b8415ece734c7a25c64cf62fcfcb33f5bb",
      "parts": 110,
      "proof_status": "UNTRUSTED prefix relative to exact163a base; no alltime or UNSAT claim",
      "solve_seconds": 789.221,
      "capture_seconds": 214.56,
      "preceding_publication_seconds": 31.884,
      "peak_rss_kib": 2050944,
      "free_bytes": 84512399360
    }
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
    "external494839": "Owns phase49 globalthird2 and conditionalbackward45..53profile501be15c; root replied that proposed54/56zero carries arefalse and is providing actualjointtrace. No repeatedcensus.",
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
    "previous_checkpoint": "e12483290d74a0ee471995b3597ae674e4277023",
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
  "resume": "Collect sole89a0 gate; repair only exact observed Lean failures, preserve logs. Publish accepted53/57 after currentmain reconciliation/maintenance. Route prepares NEW joint53 finite/actualsource from savedone-time diagnostic. Orbit owns Fifthmain metadata blocker. Constructive owns singlelivegeneration3 plus inactiveOuter49packet. No new nativequery or activeinput mutation.",
  "joint53to61": {
    "status": "NEW_COMPUTATION_COMPLETE_LEAN_DRAFT_ASSIGNED_NO_GATE",
    "owner": "route_audit source; root diagnostic/gate",
    "scope": "Original8edgeprefix53..61, actual independent53/133/213, initial[12,y,z],y10or14,z0..18. Widths3,3,3,3,2,2,2,2,1.",
    "counts": [
      38,
      76,
      82,
      122,
      70,
      92,
      94,
      150,
      14
    ],
    "attempts_per_lap": 1448,
    "pairs": [
      [
        10,
        0
      ],
      [
        10,
        1
      ],
      [
        10,
        2
      ],
      [
        10,
        4
      ],
      [
        10,
        5
      ],
      [
        10,
        6
      ],
      [
        10,
        7
      ],
      [
        14,
        10
      ],
      [
        14,
        11
      ],
      [
        14,
        12
      ],
      [
        14,
        14
      ],
      [
        14,
        15
      ],
      [
        14,
        16
      ],
      [
        14,
        17
      ]
    ],
    "directory": "research/checkpoints/4363-joint-prefix53",
    "applicability": {
      "frozen_model_sha256": "f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58",
      "outer_third_ids": [
        1221,
        3061,
        4901
      ],
      "original_outer_third_values": [
        1,
        2,
        4,
        5,
        6,
        7,
        10,
        11,
        12,
        14,
        15,
        16
      ],
      "new_relaxed_third_values": [
        0,
        1,
        2,
        4,
        5,
        6,
        7,
        10,
        11,
        12,
        14,
        15,
        16,
        17
      ],
      "removed_from_old": [],
      "not_in_old": [
        0,
        17
      ],
      "scope": "Read-only comparison; no query or propagation and no change to constructor"
    },
    "warning": "No new unarycut to oldroot;12crosspairs/lap excluded from its unaryproduct. No satisfiability, implied-network-independence or pruning outcome asserted. Representative carrywitnesses are not unique."
  },
  "outer49_original_incidence": {
    "checkpoint": "7782652b364be5950204d568008a54386f206c0f",
    "directory": "research/checkpoints/4363-constructive-reviews/outer49-original-incidence",
    "original_model_sha256": "f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58",
    "prefix_ids": [
      [
        1127,
        1128,
        1129
      ],
      [
        2967,
        2968,
        2969
      ],
      [
        4807,
        4808,
        4809
      ]
    ],
    "unarysets": [
      [
        10
      ],
      [
        3,
        6,
        8
      ],
      [
        0,
        1,
        2,
        3,
        4,
        5,
        6,
        7,
        8,
        9,
        10,
        11,
        12,
        13,
        14,
        15
      ]
    ],
    "checked_table_records": 17040,
    "touching_each_triple": 9,
    "joint_table_or_blocker": 0,
    "limitation": "Full shared-carry network may imply exclusion; no SAT claim. Readonly, no propagation.",
    "new_packet": "Constructive preparing INACTIVE3clause originalmapping append from alreadyacceptedOuter49 theorem; no activeinput change."
  }
}
```
