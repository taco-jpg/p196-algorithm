{
  "schema": "p196.fixed-original-manifest-adapter.handoff.v1",
  "status": "SOURCE_SEALED_ACTUAL_PYTHON_UNRUN",
  "scope": "Strict historical schema and original-context support for the fixed d249-to-cb552 intake. No mathematical declaration, active Lean, registry, native verifier, existing Native43 handler, or original frozen body is changed.",
  "source": {
    "bytes": 26204,
    "sha256": "00df0547dd9bc8b24de829f4709e959ed657d1ea5f3bd79c04e8aabdf634c77c",
    "git_blob": "3ffb9b35109ceaf9ff6a162918508c096275a43c"
  },
  "index": {
    "bytes": 8709,
    "sha256": "6a3de3153b89fbdd18a838718473fecba2e736a091ad5f19e66ca375acf33b28",
    "git_blob": "373dba6052b1d593e224bd3941e4eec7d053dee8"
  },
  "source_checker": {
    "bytes": 8762,
    "sha256": "df62425a2eaeb16a70080e5865591b2ec08697f4507c4f8ea0c8370218677824",
    "git_blob": "279cf55eb9369bd5c3bf7535da36a4abfb6ba00e"
  },
  "source_replay": {
    "bytes": 21328,
    "sha256": "ccd6edc7ca6e0593140d518a733f61e350dd7029c3e78c4888590070ba452166",
    "git_blob": "0f9c31f15f8157721037d7820f4e8dfeef44ce1f"
  },
  "production_operations": [
    {
      "op": "A",
      "path": "tools/audit_fixed_original_manifests.py",
      "mode": "100644",
      "after": {
        "bytes": 31784,
        "sha256": "2191c6507114146162374487f3ac919bc00fae1c4a178107d61781c19145f9f1",
        "git_blob": "a2b53bcf249a9f3125cd7a260808ca4e5b954ec7"
      }
    },
    {
      "op": "A",
      "path": "tools/fixed_original_manifest_bindings.json",
      "mode": "100644",
      "after": {
        "bytes": 332528,
        "sha256": "b7981eae3547efbd915e8d2bd8e362a1e9caf94f62077fe3aba911a15d1802a6",
        "git_blob": "668fd69c1bce5c475fdb5017c77014af8919a9ad"
      }
    },
    {
      "op": "A",
      "path": "tools/tests/test_audit_fixed_original_manifests.py",
      "mode": "100644",
      "after": {
        "bytes": 20524,
        "sha256": "1ac9175b15e95b6ec49134e0b75be175e140bb7639e56e2756888282f405f2a7",
        "git_blob": "9c1abeb58570c5996ccddfc7d95b999733dab812"
      }
    },
    {
      "op": "M",
      "path": "tools/audit_checkpoints.py",
      "mode": "100644",
      "before": {
        "bytes": 246604,
        "sha256": "ff1e6c6489e92a7515d7098c5929ea1550f1644afc5ed10d8eb8aafa32f4d49b",
        "git_blob": "043bd34c7e1af97704fef63be3851348fbec7f14"
      },
      "after": {
        "bytes": 246813,
        "sha256": "7031dd4432ebe5b89fad416a9e3f72e8ebecf972965e24a6f6c1584442e8b027",
        "git_blob": "22446c4f6a3b16983cd467ca757ff4361466e176"
      },
      "whole_inverse": {
        "bytes": 517651,
        "sha256": "4d5163bb93d44e64acf75f5b6eac7b605b48182d9d13cb269c6f591bde88a674",
        "git_blob": "c008f38447ac64d11119ab7e06875b65370508ed"
      }
    }
  ],
  "reproduction": {
    "read": "Read the complete SOURCE and every exact role in SOURCE.inputs using ordinary immutable Git blobs. All named bodies are whole-hosted.",
    "invocation": "H=new Function(inline['hash.js'])()(); result=new Function(inline['check.js'])()(H,completeSourceRaw,wholeInputsByExactRole);",
    "expected_result": {
      "bytes": 21328,
      "sha256": "ccd6edc7ca6e0593140d518a733f61e350dd7029c3e78c4888590070ba452166",
      "git_blob": "0f9c31f15f8157721037d7820f4e8dfeef44ce1f"
    },
    "source_conditions": 171,
    "metadata_model_conditions": 7899,
    "qualification": "Both executions are pure JavaScript source/metadata checks. They do not execute the proposed Python handler, 56 Python tests, historical native tools, or external payloads."
  },
  "python_cases": {
    "status": "UNRUN",
    "count": 56,
    "command": [
      "python3",
      "tools/tests/test_audit_fixed_original_manifests.py",
      "--fixtures",
      "<exact-local-original-fixtures.json>",
      "--evidence",
      "<new-output-case-receipt.json>"
    ],
    "fixture_pack": {
      "bytes": 2754147,
      "sha256": "9a02482f9498fd4e237deb17428ab5256e4c38caf3897fa48d29ec3ba5d80825",
      "git_blob": "8f2d65c8837a540dd604034b8619930d6c5b2070"
    },
    "normal_repository_discovery": "Without --fixtures the cases read the same eighteen exact original bodies from their declared canonical paths; the physical intake must be present. There is no silent skip.",
    "qualification": "The local executor is unavailable. The JavaScript model is separately qualified and does not replace actual Python cases."
  },
  "exact_original_domain": {
    "bodies": 18,
    "original_paths": 27,
    "primary_source_identity_rows": 373,
    "recorded_status_fields": 1137,
    "new_manifest_origin_rows": 16,
    "preceding_alias_origin_joins": 2,
    "binding_derivation": {
      "bytes": 3339,
      "sha256": "8616147165d0d4d9dad6852fe6e8eb820f02fb744cf79e86308a80f76acaaeda",
      "git_blob": "52116f1f2828b487e3b7be7decaf7361e3585533"
    },
    "fixtures": {
      "bytes": 2754147,
      "sha256": "9a02482f9498fd4e237deb17428ab5256e4c38caf3897fa48d29ec3ba5d80825",
      "git_blob": "8f2d65c8837a540dd604034b8619930d6c5b2070"
    },
    "bindings": {
      "bytes": 332528,
      "sha256": "b7981eae3547efbd915e8d2bd8e362a1e9caf94f62077fe3aba911a15d1802a6",
      "git_blob": "668fd69c1bce5c475fdb5017c77014af8919a9ad"
    }
  },
  "handler_contract": {
    "entry": "inspect(name, value, rows, *, root, validator_role=None)",
    "selection": "Select only an explicitly bound original validator role. The canonical path identifies the current regular file to read; its original role must be supplied by explicit preserved context. Verify whole raw bytes, parsed JSON equality, original schema, typed source identities and recorded status fields before returning historical metadata observations.",
    "canonical_roles": "Renaming does not hide the original manifest role. Apply the 16 new-file metadata rows and two preceding owner joins explicitly during public map composition.",
    "unchanged_fallback": "Unknown schemas fall through to the existing dispatcher; named selected schemas with changed bytes or invalid context fail closed.",
    "filesystem": "Regular files only, bounded reads, explicit root containment and no symlink/traversal acceptance. No network, subprocess, external archive extraction, cache restoration or writes.",
    "authority": "Historical statuses remain source-specific. No fresh native, official-object replay, external-object rehash, runtime ownership or construction acceptance is granted."
  },
  "dispatcher": {
    "before": {
      "bytes": 246604,
      "sha256": "ff1e6c6489e92a7515d7098c5929ea1550f1644afc5ed10d8eb8aafa32f4d49b",
      "git_blob": "043bd34c7e1af97704fef63be3851348fbec7f14"
    },
    "after": {
      "bytes": 246813,
      "sha256": "7031dd4432ebe5b89fad416a9e3f72e8ebecf972965e24a6f6c1584442e8b027",
      "git_blob": "22446c4f6a3b16983cd467ca757ff4361466e176"
    },
    "whole_pair": {
      "bytes": 517651,
      "sha256": "4d5163bb93d44e64acf75f5b6eac7b605b48182d9d13cb269c6f591bde88a674",
      "git_blob": "c008f38447ac64d11119ab7e06875b65370508ed"
    },
    "exact_added_spans": 2,
    "native43": {
      "bytes": 10020,
      "sha256": "80bde99fd580aabd3b65a2440d2819f2d1ff6ac708b94e7c0f190a9decc981e2",
      "git_blob": "02cbc6ae4580ef9a907fddef48119018b9587fbe"
    },
    "native43_import_call_and_helper_literal": true,
    "all_other_dispatch_branches_literal": true
  },
  "preserved_author_corrections": {
    "helper_chain": [
      {
        "bytes": 27175,
        "sha256": "45aeb779370a9b24e8a9f6c24b9705cef6c5186838ca0311f7ee03c621d86b61",
        "git_blob": "c1151e93ec44492418fe9bdcad7f871f4919f8b9"
      },
      {
        "bytes": 63616,
        "sha256": "1308e2f16a21cef1fe35f6010036d424ba157fbadca19ad7dc7477fd1f3c0289",
        "git_blob": "84d74756090f2f883bb6493ac71859d1cada09dd"
      },
      {
        "bytes": 69184,
        "sha256": "09f13cd3aae6900b584d7becea7f47f415e2cbbb89b4b69ecc69ffc36bf92529",
        "git_blob": "bb5e495775aee3dc8abd5277ef79ce9b9b699575"
      },
      {
        "bytes": 69198,
        "sha256": "08d971afb702f04a1500097553b77434b01f3cf608abf616e4fe28a829f67e06",
        "git_blob": "0291b7c0b699407d282c927b4691b6777dabaa67"
      }
    ],
    "test_chain": [
      {
        "bytes": 18740,
        "sha256": "f4ec3cd8ceee7be43e201cc5fbfd40e2c8cee84be0889559237a061afbb93b94",
        "git_blob": "3fcecdd275c938531b1fff2b4937021c74172bb3"
      },
      {
        "bytes": 1573,
        "sha256": "6d1ef65d81061987068483c27f985bd37bbc60066a4b18029d3e6e2d20f35b6e",
        "git_blob": "6776a4d68b1abfdec6d54924ecff6dc2672c28ae"
      },
      {
        "bytes": 19546,
        "sha256": "8fefc8d136f28e204900a0f6ef40ae8826274e1bace8038ea4b60a9fcd104ccc",
        "git_blob": "619d8316cbd139b19428bd87fce2aaee57ed6f7a"
      },
      {
        "bytes": 1773,
        "sha256": "06c259fe594b541933a3fc92c7e5c58edb97dfda6dc4791966294dbdaeb7458f",
        "git_blob": "e26586891a2ae55d2f8c64b8e8adc1f42b0234a1"
      },
      {
        "bytes": 20524,
        "sha256": "1ac9175b15e95b6ec49134e0b75be175e140bb7639e56e2756888282f405f2a7",
        "git_blob": "9c1abeb58570c5996ccddfc7d95b999733dab812"
      }
    ],
    "observations": [
      {
        "bytes": 649,
        "sha256": "a0848d0399f80b7bb0f3924c5460e077272e3bc12395e6a62b321979ca17cead",
        "git_blob": "e8805ea15c3fe057ef0ffcdf9e7b22ac51e80875"
      },
      {
        "bytes": 876,
        "sha256": "4622cded3706600283d0526d51cb4e157966281413e3eff2e8e7a7fb69451697",
        "git_blob": "19677e499c4fd9eaad0854f3f3751e00d1738bce"
      },
      {
        "bytes": 224,
        "sha256": "9ecdae4db95600ce65929ee65c3fcd80cad00c16c26fcd09b6b930960dadbd88",
        "git_blob": "116280bd74cff146b06759dfaff2b8da1356341b"
      }
    ],
    "qualification": "These unreleased author/parser/test-observer corrections retain full before/after inverses, original manifests and historical statuses. No earlier Python success is asserted."
  },
  "original_status_limits": {
    "guard_controls": "Exact planned sources and original compile/type/axiom scope; separate_official_object_checker remains false.",
    "guard_caches": "Exact prior fresh/qualified object identities and their recorded receipts; no new compilation or external-object rehash.",
    "ffba": "Prepared/frozen source control and failed/unentered predecessor qualifications; configured checker is not an executed checker.",
    "transport": "Exact provider/member/fragment/alias metadata, with complete/partial and publication-preparation scopes retained. No archive retrieval or payload execution."
  },
  "context_requirement": {
    "proposal": {
      "bytes": 42869,
      "sha256": "eaef9514c1eb3aa47f88ef006fc89102f5a4f325233c9174f8cc6c598e4faf82",
      "git_blob": "5a8076ac8e48be8e47be32d8c73ad4cfc26aa1c9"
    },
    "new_manifest_origin_rows": 16,
    "preceding_alias_origin_joins": 2,
    "all_original_roles": 27,
    "metadata_rows_applied": false,
    "unknown_or_changed_named_schemas_fail_closed": true
  },
  "physical_overlay": {
    "handoff": {
      "git_blob": "df86b20399269120fd941cf8a019c80fa2610dc5",
      "bytes": 12323,
      "sha256": "49cefed1604ff9bf5c8c2fd52883a48d2e81a6df31c94e7b25e65f73bcae6564"
    },
    "unchanged": true,
    "scope": "The 2,071-addition overlay remains separate. Full parent membership, 535 selected aliases, language/backlog ownership and Root composition remain separate."
  },
  "ownership": {
    "author": "/root/recovery_source_review",
    "independent_review_actual_python_public_gates_composition_publication": "Root"
  },
  "actual_candidate": null,
  "adoption": null,
  "original_endpoint_requests": 0,
  "refs_changed": false,
  "native_execution": false
}
