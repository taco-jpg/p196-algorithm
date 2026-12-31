{
  "schema": "p196.public-capacity-and-order.HANDOFF.v1",
  "status": "READY_INERT_SOURCE_PROPOSAL",
  "SOURCE": {
    "bytes": 855621,
    "sha256": "313dc59ea7c320e3f4a012e6ebb5c1fdde4f65e535cfa5b4d6d88132537ff4ea",
    "git_blob": "9621f4ccf4b46c560f45bbd86003d8bd37e084dc"
  },
  "INDEX": {
    "bytes": 12940,
    "sha256": "2f3eb3980a85e486457db9857c863aa4bf2c8c652a73b7399e585a99fa22a80c",
    "git_blob": "a092af72a8e2d4f78ce1160633fe4f8c5f669974"
  },
  "checker": {
    "bytes": 12880,
    "sha256": "ec56b155105e1b02c2edac8c8d32d70e525d41c58f94e40d6231f355d7a1d78c",
    "git_blob": "b247381ea955584d4d63dc1a4a1f7e70d5938dfa"
  },
  "replay": {
    "bytes": 5254,
    "sha256": "afffd7b462a64141ea8de2b7e70082836b7520186ffb6a7b1b757e34cb230b76",
    "git_blob": "0e31ee790f4aa3294175058254adf12aa226a1dc"
  },
  "invocation": "new Function(checkerRaw)()(H,SOURCEraw,externalByExactRole,'check')",
  "external_records": [
    {
      "role": "current_additions.compact.json",
      "identity": {
        "bytes": 3818306,
        "sha256": "cfe58429a39c11bcb06768b00afb18bf984a7a170b3c96c27df27da1e822d2d9",
        "git_blob": "07a6c61398df7c748ad043f1b1ae82ab55c15735"
      }
    },
    {
      "role": "original-failed-derive-result.json",
      "identity": {
        "bytes": 453245,
        "sha256": "d352791660f719773c3ff40db976fad23f9d00ce81b2a507c231f0581664b944",
        "git_blob": "9c9e2a951efdf3be6f2ea9b50644d9823a91dcec"
      }
    },
    {
      "role": "next-original-additions.json",
      "identity": {
        "bytes": 920237,
        "sha256": "0f83373f611c607241a9f9c0e51a06dcc7996a702ff545ea9e0a2239d34b0c7b",
        "git_blob": "5ec82688c7fefb5dbc69e23e6309fde855832210"
      }
    }
  ],
  "current_helpers": {
    "core": {
      "bytes": 31553,
      "sha256": "11c01ac5fa55e4366e6b45deef14342977bfc1586d363c15f97781b2998835fa",
      "git_blob": "f928f01222c64d34589e4b2bf1fbf328b9e4e345"
    },
    "cli": {
      "bytes": 31654,
      "sha256": "d1e9e1a8003972d7ed937cebca054d9ac063ec92ec167bea1b90ea5d3428eb68",
      "git_blob": "2b1b22a066b87e0fb61075d9907cdfef5c05f91c"
    },
    "publisher": {
      "bytes": 45412,
      "sha256": "3ac370cfd64d40618e4942230f632875e53c8443579d60acea73c185226e3cfe",
      "git_blob": "515800f22b1d00ecbe350313c8b8aff6f78c5d38"
    },
    "new_tests": {
      "bytes": 11009,
      "sha256": "587b315d25eb7e560e57d67deb49fcf7a26b0f848a75b56a746cebc11772968c",
      "git_blob": "7d1cc952a49a9b7010c29a1b56d5996d098c079f"
    }
  },
  "whole_production_correspondence": {
    "bytes": 235410,
    "sha256": "d229f72f2fe3225c23d0498037f0159c729fe3f28d9154812028641398e9d0ba",
    "git_blob": "5a2b9c24d70b28e0eff4b8584b918806d3a4372e"
  },
  "cases": {
    "fixture_map": {
      "bytes": 6221,
      "sha256": "3452cd8e123f9cb0328ac0a14c647784c39f6453f1da9037a0a7cbeaf1f282f5",
      "git_blob": "e94d667c3fd477d72a25a5fdfa9cbf114bbe272a"
    },
    "files": 15,
    "whole_fixture_bytes": 4230049,
    "literal_public_cases": 62,
    "literal_publisher_cases": 30,
    "new_cases": 9,
    "total": 101,
    "current_results": null,
    "exact_entry": "python3 -I -B -c \"import sys,unittest; sys.path.insert(0,'.'); modules=['test_public_manifest_rebinding','test_public_outputs','test_public_capacity']; suite=unittest.TestSuite(unittest.defaultTestLoader.loadTestsFromName(n) for n in modules); assert suite.countTestCases()==101; result=unittest.TextTestRunner(verbosity=2).run(suite); raise SystemExit(0 if result.wasSuccessful() else 1)\""
  },
  "source_result": {
    "records": 36,
    "checks": 8305,
    "qualified_JS_models": 12,
    "production_pairs": 3,
    "production_spans": 7
  },
  "capacity": {
    "path_guard_before": 100000,
    "proposed_finite_path_guard": 120000,
    "manifest_guard": 100663296,
    "first_exact_A_rows": 12061,
    "first_old_constructor_bytes": 4045740,
    "first_short_constructor_bytes": 3358263,
    "earlier_never_published_rows": 74420,
    "earlier_reason_saving": 4241940,
    "next_exact_original_rows": 2042,
    "next_old_constructor_bytes": 680238,
    "next_short_constructor_bytes": 563844,
    "exact_R_lineage_extra_bytes": 583,
    "known_conditional_subtotal": 99266419,
    "remaining_before_unmeasured_deltas": 1396877,
    "known_original_path_count": 107217,
    "seven_planned_English_minimum": 107224,
    "remaining_path_slots_after_that_minimum": 12776,
    "final_paths": null,
    "final_manifest": null,
    "final_fit": null,
    "required_unknowns": [
      "Normalized replacement destinations for currently unadopted3ce A selection",
      "All next English/navigation/proof support rows",
      "Actual language/backlog owner deltas",
      "All final catalog/reference/checkpoint binding deltas"
    ]
  },
  "reason_scope": "Only the new unowned constructor changes its83-byte generic reason to26 bytes. No existing manifest record, path/blob/mode, R lineage, original source/table or accepted byte grammar changes. The exact context target reconstructs the former generic phrase; complete selected plan and each extension body remain in required receipts.",
  "generator_order": {
    "configuration": {
      "bytes": 21832,
      "sha256": "b94dac690b0edc6b399ef36364104c0b481ea1979f70befa3a273e398622479a",
      "git_blob": "a6a8b551f1fd9b74c26811f81e8418b9802627a4"
    },
    "families": [
      "catalog",
      "references",
      "checkpoints"
    ],
    "sweeps": 3,
    "selected_commands": 39,
    "total_driver_phases": 48,
    "prior_critical_flags": "All literal; final non-short-circuiting audit failures still prevent PASS/publication."
  },
  "unrelated_bounds": "Splices remain200000 and phase evidence rows100000 despite the larger path cap; all byte/directory/stream/CPU/wall/process limits stay literal.",
  "limitations": {
    "physical_first_A_adoption": "HOLD for separately reviewed normalized destinations; frozen old row measurement is not a future runtime selection.",
    "parent_target_plan": "Root must bind actual integrated target, all adoptions/extensions and current whole source pins. The old6b/c7 plans are evidence, not a new authority.",
    "publisher": "Requires all actual successful20 output bodies,39commands/48 phases, all complete proof parts and exact final manifest <=100663296. No failed or synthetic result is admitted.",
    "production_authority": null,
    "current_DATA": null,
    "native_credit": false,
    "original_endpoint_requests": 0,
    "ref_changes": 0
  },
  "retained_author_observations": [
    "Initial projection JavaScript used a strict directive with a default parameter; parse failure happened before any model/provider work. Complete original source and correction are retained.",
    "Manual new-fixture review corrected the path-escape expected error class to literal R.Refusal, without changing production code or any old test.",
    "Initial source checker incorrectly assumed all critical flags true. Complete failed checker/observation retained; exact original per-stage flags now compared."
  ],
  "next_work": "Independent exact source review and actual101 synthetic cases. Naming/layout corrections and final whole-map measurement remain separate."
}
