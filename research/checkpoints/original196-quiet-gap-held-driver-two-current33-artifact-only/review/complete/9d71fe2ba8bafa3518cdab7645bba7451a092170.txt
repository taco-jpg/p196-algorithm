CAP_COPY_POLICY_PIN = json.loads(r'''{"bytes":11578,"sha256":"f6b2c5ec245ab38fec572c58353982e68c07c77b55b10aea65fef0028ff87744","git_blob":"1131fecb3db07e929252ba40994af92a036a36e4"}''')
CAP_COPY_POLICY = json.loads(r'''{
  "schema": "P196_ACCEPTED_COMPLETE_CAPS_COPY_POLICY_V1",
  "status": "ORIGINAL_THREE_GATE_PASS_AND_PHYSICAL_ZLIB_QUALIFIED",
  "provider": {
    "module": "P196.OriginalCountObserver.QuietGapCompleteCaps",
    "source": {
      "bytes": 21692,
      "sha256": "82acf7f6ea9eb1ca3f63936348c339a7a7a2b916f0ea15521937448de6a70476",
      "git_blob": "0692c93f15b5126aa19731925ed20be868b6da77"
    },
    "object": {
      "bytes": 1050416,
      "sha256": "2c2f8ed3a086c0de23a357793fb61c5eb204dea3b1ffd1cc8a47007fdff0c67d",
      "git_blob": "33b75da3a1247bc2d67f916c34417ec24f5d61fa"
    },
    "imports": [
      "P196.OriginalCountObserver.QuietGapInverseStock"
    ],
    "status": "EXACT_ORIGINAL_THREE_GATE_PASS_PHYSICAL_ZLIB_COPY",
    "qualified_receipt": {
      "bytes": 64777,
      "sha256": "3262de05ef286a347eb8318322e4f1e75ea5f123fbdc8516538747bf9e130c06",
      "git_blob": "683d5095f12f99d5506214aff6f98748b50b663d"
    },
    "root_adoption": {
      "bytes": 14895,
      "sha256": "9f9f324f51c6ab2673a272c73be9a7aa8d53ed04e3d3cde9b2db7eed0fea3576",
      "git_blob": "2495ac0de1a1bb2739ce282ada62bacaf299458f"
    },
    "original_target_index": 1,
    "original_run": "53327476343",
    "original_job": 165150065650,
    "original_head": "ec90be2982d73992b6061a9bd5ab70eb935bbc2c",
    "original_entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
    "original_binding": {
      "bytes": 13574,
      "sha256": "f0a9edcdb4e9b1d442c10ef9c334055dc1ad423034cda8a966a4934be8f73299",
      "git_blob": "fa6f5d412bfd826f7e02127492b70740cd1e4b29"
    },
    "original_binding_path": "research/checkpoints/ffba-left-tail-verified52/original_source_entries/0692c93f15b5126aa19731925ed20be868b6da77.json",
    "original_binding_commit": "1b54f37447f2e77a7ec3831f229cf30019cafca8",
    "ordered_audits": [
      "P196.OriginalCountObserver.QuietGapCompleteCaps.zero_caps_exact",
      "P196.OriginalCountObserver.QuietGapCompleteCaps.overflow_zero_caps_exact",
      "P196.OriginalCountObserver.QuietGapCompleteCaps.overflow_nine_caps_exact",
      "P196.OriginalCountObserver.QuietGapCompleteCaps.cap_counts",
      "P196.OriginalCountObserver.QuietGapCompleteCaps.family_parents_exact"
    ],
    "ordered_imported_audits": [
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.zero_caps_exact",
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.overflow_zero_caps_exact",
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.overflow_nine_caps_exact",
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.cap_counts",
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.family_parents_exact"
    ],
    "imported_full_type_names": [
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.zeroCaps_definition",
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.overflowZeroCaps_definition",
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.overflowNineCaps_definition",
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.parents_definition",
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.zero_caps_exact",
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.overflow_zero_caps_exact",
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.overflow_nine_caps_exact",
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.cap_counts",
      "P196.OriginalCountObserver.QuietGapCompleteCapsAudit.family_parents_exact"
    ],
    "imported_full_type_driver": {
      "bytes": 6600,
      "sha256": "4b63b0f0e2dc6cc36aa2bfdce81925d119f149b66902aa5ff6c741578e4c2e2a",
      "git_blob": "9468d14d7dcb6565a6e4a79a016b63a99f3a02e8"
    },
    "transport": {
      "kind": "BOUNDED_ZLIB_GIT",
      "payload": {
        "bytes": 296242,
        "sha256": "bc007af927c564db21e14fbadd2682d0cc74b34d003f4a657eef98629bc4b71d",
        "git_blob": "c962de9791006b489a93b82ed4f8d052876cd2e8"
      },
      "maximum_decoded_bytes": 1050417
    },
    "transport_receipt": {
      "bytes": 5450,
      "sha256": "5788fe3ed8ff49641f9649300b5cec6ad95548e6478d47bb9229ee865855243f",
      "git_blob": "b2aa528f5b73783375ea3084a91137453c57efef"
    },
    "physical_readback": {
      "bytes": 408732,
      "sha256": "7eef07ddae7b3f9a295ab952ebe56bf970b76a199cbb2f45ab4dc45ca79fc4d8",
      "git_blob": "94b7c313f8a964c1888f1986264efe96839702e5"
    },
    "materialization": {
      "bytes": 4862,
      "sha256": "897c2d784952fc6d2bf94bb7915518954a34e91090b6eb7bec98ecaf217e1c3c",
      "git_blob": "1458f0bfcb0ad7868b86ec315543676414e8239b"
    },
    "physical_qualification": {
      "bytes": 3649,
      "sha256": "04bc7bde32c4b9c5e813df53aaf51842d47d34ff432aa9ceecec6d6c038380a2",
      "git_blob": "a13ebed903fe8b4909894febf65085b020162aa0"
    },
    "physical_path": "research/checkpoints/original196-quiet-gap-complete-caps-object-once-zlib-transport01/object/33b75da3a1247bc2d67f916c34417ec24f5d61fa.olean.zlib",
    "physical_commit": "bcedb5daa7a7957f3402549fb35b12fe5cdd32c3",
    "original_transport_manifest": {
      "bytes": 3133,
      "sha256": "15bd1f5d059407543c0765c7b97592fe21d0555cd9000d691c6a4f95a135e170",
      "git_blob": "dba14002dbcfeef8922670da0cb9fe76baf8f08e"
    },
    "descriptor": {
      "bytes": 1062,
      "sha256": "cc4301b14c0bfd22891987aab9abdae10ec20b4b1fffe7c68a385582f81cee7a",
      "git_blob": "942c6f5cabda763c9729a1402e2e102b66b84be8"
    },
    "descriptor_physical_readback": {
      "bytes": 2000,
      "sha256": "3102d2c1146403c2365ce56e55056d051737a04b4395dafd472249c536a22412",
      "git_blob": "5b32d4d074e2547a8d4939fd2a98ff490e70345c"
    },
    "physical_copy_available": true,
    "compiler_invocations_in_current_context": 0,
    "checker_replays_in_current_context": 0
  },
  "original": {
    "run": 53327476343,
    "job": 165150065650,
    "head": "ec90be2982d73992b6061a9bd5ab70eb935bbc2c",
    "workflow_id": 478027945,
    "probe_artifact": 18477064910,
    "initial_context_artifact": 18477354093,
    "controller": {
      "bytes": 1194997,
      "sha256": "7a79d7f4988312fce7143371cf2211e85f2806fc46b123fb8c1f4061fdac849c",
      "git_blob": "c05436c6a3008fc4140a95e67c2030de797c5c78"
    },
    "runtime_root": "/home/runner/work/_temp/original196-quiet-gap-family-repair02-four-source-current32-artifact-only-53327476343",
    "source_entry_kind": "FRESH_ORIGINAL_FIRST_COMPILATION",
    "source_count": 4,
    "provider_count": 32,
    "selected_original_target": 1,
    "expected_inline_audits": 5,
    "expected_imported_audits": 5,
    "expected_full_types": 9
  },
  "physical": {
    "run": 53330484499,
    "job": 165159629934,
    "head": "7d6df5a201f690912d9aed142fffb32fb3ec4b12",
    "prefix": "research/checkpoints/original196-quiet-gap-complete-caps-object-once-zlib-transport01",
    "workflow_path": ".github/workflows/original196-quiet-gap-complete-caps-object-once-zlib-transport01.yml",
    "controller": {
      "bytes": 20799,
      "sha256": "b0b7e61825fdd410c82ec56303f689946490727e823741242efda554ce7e5b78",
      "git_blob": "20f6b1d6657f680f6295194f39f51f19c882d26a"
    },
    "root_review": {
      "bytes": 3627,
      "sha256": "f4ee55004b0904c03a9207af5c47ac35b2cdacc82dbe4e1eb5be0a70db506092",
      "git_blob": "d44c98b3d70b87eb057b7f3ff957065c0a26e696"
    },
    "limits": {
      "http_requests": 4,
      "signed_redirects": 1,
      "http_seconds": 20,
      "wall_seconds": 180,
      "cpu_seconds": 60,
      "address_space_bytes": 536870912,
      "metadata_bytes": 1048576,
      "tar_bytes": 16777216,
      "members": 16,
      "chunk_bytes": 16384,
      "maximum_chunks": 256
    },
    "output_transport": {
      "kind": "BOUNDED_ZLIB_GIT",
      "algorithm": "zlib",
      "level": 9,
      "wbits": 15,
      "maximum_payload_bytes": 4194304,
      "maximum_decoded_bytes": 1050417
    },
    "allowed_members": [
      "compile.stderr.txt",
      "compile.stdout.txt",
      "compile_receipt.json",
      "object/P196/OriginalCountObserver/QuietGapCompleteCaps.olean",
      "source/P196/OriginalCountObserver/QuietGapCompleteCaps.lean"
    ],
    "chunk_bytes": 16384,
    "chunks": 19,
    "last_chunk_bytes": 1330,
    "frames": 23,
    "path": "research/checkpoints/original196-quiet-gap-complete-caps-object-once-zlib-transport01/object/33b75da3a1247bc2d67f916c34417ec24f5d61fa.olean.zlib",
    "commit": "bcedb5daa7a7957f3402549fb35b12fe5cdd32c3",
    "descriptor_path": "research/checkpoints/original196-quiet-gap-complete-caps-object-once-zlib-transport01/object/QuietGapCompleteCaps.carrier.json"
  },
  "original_pins": {
    "original_manifest": {
      "bytes": 90686,
      "sha256": "33245353331e5662139455ac5c493143023f9bc2598fe150dd03adb05f0c30d9",
      "git_blob": "05656700bce0b19fd0e3e84049370c7f7e73ff54"
    },
    "original_source_catalog": {
      "bytes": 218826,
      "sha256": "09717c679874485c742edc0a075fe4b730ec90b7ee1ef1ceae2ec77352f94f96",
      "git_blob": "6c92c6312a89d0ddd050044e7844d1cc9df6ceca"
    },
    "original_provider_catalog": {
      "bytes": 126182,
      "sha256": "5d23c63550118ded9ef230e4d4b89d09460994b7eb8c98e3df9b00fed37e568a",
      "git_blob": "2d3a4a106294b8370b9c990f86def81030786ede"
    },
    "cap_receipt": {
      "bytes": 64777,
      "sha256": "3262de05ef286a347eb8318322e4f1e75ea5f123fbdc8516538747bf9e130c06",
      "git_blob": "683d5095f12f99d5506214aff6f98748b50b663d"
    },
    "cap_adoption": {
      "bytes": 14895,
      "sha256": "9f9f324f51c6ab2673a272c73be9a7aa8d53ed04e3d3cde9b2db7eed0fea3576",
      "git_blob": "2495ac0de1a1bb2739ce282ada62bacaf299458f"
    },
    "cap_creation_custody": {
      "bytes": 200326,
      "sha256": "b3f674913393115f13665c01f29c656efee4dac6f410d2091551924509a1e208",
      "git_blob": "e876f5ff2eb68d34604901d5a754cd79771d4532"
    },
    "cap_raw_admission": {
      "bytes": 3652,
      "sha256": "98d0297e72c004af7aa58e9eeb299674b0f6d1c78fe4c356ca5ef271e5106836",
      "git_blob": "643d274b87837adeadb2654593ba83cfdcf8ed63"
    }
  },
  "physical_pins": {
    "transport_receipt": {
      "bytes": 5450,
      "sha256": "5788fe3ed8ff49641f9649300b5cec6ad95548e6478d47bb9229ee865855243f",
      "git_blob": "b2aa528f5b73783375ea3084a91137453c57efef"
    },
    "transport_manifest": {
      "bytes": 3133,
      "sha256": "15bd1f5d059407543c0765c7b97592fe21d0555cd9000d691c6a4f95a135e170",
      "git_blob": "dba14002dbcfeef8922670da0cb9fe76baf8f08e"
    },
    "reconstruction": {
      "bytes": 4862,
      "sha256": "897c2d784952fc6d2bf94bb7915518954a34e91090b6eb7bec98ecaf217e1c3c",
      "git_blob": "1458f0bfcb0ad7868b86ec315543676414e8239b"
    },
    "physical_response": {
      "bytes": 408732,
      "sha256": "7eef07ddae7b3f9a295ab952ebe56bf970b76a199cbb2f45ab4dc45ca79fc4d8",
      "git_blob": "94b7c313f8a964c1888f1986264efe96839702e5"
    },
    "qualification": {
      "bytes": 3649,
      "sha256": "04bc7bde32c4b9c5e813df53aaf51842d47d34ff432aa9ceecec6d6c038380a2",
      "git_blob": "a13ebed903fe8b4909894febf65085b020162aa0"
    },
    "descriptor": {
      "bytes": 1062,
      "sha256": "cc4301b14c0bfd22891987aab9abdae10ec20b4b1fffe7c68a385582f81cee7a",
      "git_blob": "942c6f5cabda763c9729a1402e2e102b66b84be8"
    },
    "descriptor_physical": {
      "bytes": 2000,
      "sha256": "3102d2c1146403c2365ce56e55056d051737a04b4395dafd472249c536a22412",
      "git_blob": "5b32d4d074e2547a8d4939fd2a98ff490e70345c"
    }
  },
  "original_status_preserved": "PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS",
  "original_adoption_pending_physical_flag_preserved": true,
  "source_compiles": 0,
  "checker_replays": 0
}''')
CAP_PROVIDER_SPEC = CAP_COPY_POLICY["provider"]
CAP_ORIGINAL_PINS = CAP_COPY_POLICY["original_pins"]
CAP_PHYSICAL_PINS = CAP_COPY_POLICY["physical_pins"]
CAP_COPY_VALIDATED = False
