{
  "schema": "p196.fixed-intake.d249-cb552.normalized-overlay-handoff.v2",
  "status": "INCOMPLETE_CONTINUE_EXECUTION",
  "scope": "The complete normalized subject overlay is physically preserved. The final normalized preceding repository parent and all 535 exact alias memberships remain pending, so this overlay must not replace a full repository tree.",
  "interval": {
    "before": {
      "commit": "d249659025bd20d8603d711c29f89e9d632aafc0",
      "tree": "5734d31b942bc91c41caea800480c8f7fffd3d33"
    },
    "after": {
      "commit": "cb552184365e17fd856a61ab65962f601dddcd5d",
      "tree": "94e57a98bc63c0bdcb10a1c2d846d19073cf8f19"
    },
    "commits": 50,
    "versions": 4409,
    "distinct_typed_contents": 2577,
    "beforeimages": 11
  },
  "original_history": {
    "handoff": {
      "git_blob": "39b6ad66b87f358f94119d68bd286af0e99494cd",
      "bytes": 6676
    },
    "source": {
      "git_blob": "2516810e31e938f56a8dbffebfe3da4bddbbf9a4",
      "bytes": 113926,
      "sha256": "7397d505fb70a9da46d124cd5771b2fa9d4b9e108640d92d8c441302b9941ab8"
    },
    "index": {
      "git_blob": "3c478bf73cc0cd5466307b170bd325b2813bd823",
      "bytes": 60752,
      "sha256": "a8f03842acd50be5575c0c78b4a705fdd798a71bae5b0aa27e2bbda789615b0f"
    },
    "versions": {
      "git_blob": "ac68c455c09365f82edb8926d6b13d53ca0a7f6c",
      "bytes": 2130832,
      "sha256": "2081773e719bb5b820b62613bd7071b6fbeb09c6f1aa569e11870d476a15f939"
    },
    "version_proof": {
      "git_blob": "a7e8acede5f09c02eddcbe82b311f53eed348024",
      "bytes": 3155753,
      "sha256": "92066f45625f78a65dc7673eac5a3dddd330c556a8a957b9f76cd6f1681b26a4"
    },
    "stage_index": {
      "git_blob": "9d249161c8351126f3bb7d22c8309e0f4ce320b7",
      "bytes": 313364
    },
    "carry": {
      "git_blob": "a3daf687f99f5329090fcc527e8b5f9d78304d9e",
      "bytes": 16520
    },
    "reproducer": {
      "git_blob": "b86da033f672e3043500a56cb18f17c361a95853",
      "bytes": 5294
    }
  },
  "prior_handoff": {
    "bytes": 11926,
    "sha256": "c813932f33e83ba9e4a2d5f1a4e780f5b7683d67052b6f3b90c3b85648ec5c8f",
    "git_blob": "63bb1009fc6a669320457bba517fdff7c7ce31f6"
  },
  "actual_overlay": {
    "schema": "p196.fixed-intake.complete2071-overlay.actual.v1",
    "status": "PASS_OVERLAY_ONLY",
    "commit": "de9e34346e1634ed2d3fd6db1f79ab8eed18dd69",
    "tree": "b8dcef8da77e97b439bf4a15b8182496a3bea287",
    "ordered_parents": [
      "3fd1bae1f680dc3e1918950c0dac4f839e4411af"
    ],
    "operations": {
      "bytes": 932668,
      "sha256": "7741942d9958fec0694118b1a12f784d242946ed078cbd2538ba8ca894575747",
      "git_blob": "0adfe6655122c916b81485620ab270a64871640b"
    },
    "provider": {
      "bytes": 814769,
      "sha256": "38e57cccbca27849f5535a982c294473a7c5d0930b37bfebe7b00bd28430c53f",
      "git_blob": "ee1eecc849da04d228947e6f9034ca7a239f7685"
    },
    "commit_provider": {
      "bytes": 1589,
      "sha256": "5ee60b3342555a192b89e4728d9b7b432c8f3d2d15e72d7b023d005579c1aa29",
      "git_blob": "ad290f8daccd008ee2c4d370adca559185ae7295"
    },
    "authored_index": {
      "bytes": 12093,
      "sha256": "8f6c41a83fd495c2642cd3bd21828aae41ced5c70213379331a80b800a91c61d",
      "git_blob": "d0869c8cdc19e9b8cd7da3f8edba2508f56167e7"
    },
    "counts": {
      "leaves": 2071,
      "original_payloads": 2042,
      "support": 29,
      "directories": 457,
      "conditions": 2535
    },
    "prior_original_overlay": "37e45eb2c35852024bf01ec0ac6bde93cce44b0f",
    "full_original_overlay_preserved": true,
    "whole_inverse_to_prior_overlay": true,
    "whole_inverse_to_empty": true,
    "canonical_parent": null,
    "repository_candidate": null,
    "refs_changed": false,
    "native_execution": false,
    "qualification": "Fresh actual tree/commit proof for the complete detached overlay. Final normalized repository-parent composition, all 535 aliases and separate metadata owners remain pending.",
    "source": {
      "bytes": 17093,
      "sha256": "69998467f5a90eec549a4e3ee5f2cfceef855c273f218153959db3a0dce44c99",
      "git_blob": "177c3e78f2d2c3eb427c89ac5bb45819fabd7fd5"
    },
    "checker": {
      "bytes": 4645,
      "sha256": "12f1e14b5b0dce9340c502f87dad498e9db449b4d850002c3370692be183073a",
      "git_blob": "6e45b15843bac44416c708f4d86c9925552687a5"
    },
    "replay": {
      "bytes": 2515,
      "sha256": "afbda2517a95b733779c7efd8097e5ad5dfc133659c1fc84a2f324702594b698",
      "git_blob": "1a318a0b1e43894fd469c1db22a8d25d64cf8579"
    },
    "invocation": "H=new Function(inline['hash.js'])()(); T=new Function(inline['raw-tree.js'])(); build=new Function(inline['build.js'])(); result=new Function(inline['check.js'])()(H,T,build,completeSourceRaw,wholeInputRawByExactRole);"
  },
  "routes": {
    "whole_computed_only": {
      "bytes": 7127986,
      "sha256": "153e93a630370c71492d8efd55ea658a91958518a83536ad2c8a435125c24fad",
      "git_blob": "d8822ea447711de4304c8c222a63d74c02dd83f4"
    },
    "bounded_delivery": {
      "bytes": 6097,
      "sha256": "267b57e49137b0ef37cb3b4b28e456675704d5d80c04a91ba22598d961a8ccbf",
      "git_blob": "3e9e8298a76eb0a1be2099cfb3af5396cae7b6a9"
    },
    "normalizer": {
      "git_blob": "7cff7e48725e36ccfcd823d7836813c9eec7f9a9",
      "bytes": 3683
    },
    "complete_inverse": {
      "git_blob": "981b03d7d01abfc01001d0b0a57814d8ed1fde85",
      "bytes": 95857,
      "sha256": "b2b58ef91561755f0f78f52962104aedd08b120b658360b341b741e420a9319f"
    },
    "prior_route_delivery": {
      "git_blob": "912f6c38b006a239b0aeb2440231e8432d4f0b8f",
      "bytes": 5985
    },
    "original_alias_locator": {
      "git_blob": "8a0da6203d319b9ef96e30eaefaab6ef8327120a",
      "bytes": 1022938
    },
    "normalized_211_mapping": {
      "git_blob": "316faf9f74a44e2b7d146a5df1248434e8e5ef61",
      "bytes": 138752,
      "sha256": "936b214bcd562faf0f6aa962d6dd2165d445b901b0c4562aeee5ad14cf56195b"
    },
    "existing_aliases": 324,
    "preceding_intake_aliases": 211,
    "actual_final_parent_membership": "PENDING"
  },
  "source_status": {
    "builder": {
      "git_blob": "8831252fdf7a635e334d16dcd80c3546db285412",
      "bytes": 7971
    },
    "whole_inputs": {
      "git_blob": "5e1708978343ffe17f94e6b84c72be36c246a8dd",
      "bytes": 1286847,
      "sha256": "3b402c5398b47f968c22935dbf8d0733130d5321ced3ce6868504a4b7ae6dac0"
    },
    "whole_result": {
      "git_blob": "77b795772a74b94750d908670a21d930c9099060",
      "bytes": 1296883,
      "sha256": "b8614349b56a35467e2b6e7d98f3f7f5a69d1815cabd66ffed405b8e535c530c"
    },
    "whole_text_pack": {
      "git_blob": "1dc6881bada5f2484221ebad5618c3587c9af665",
      "bytes": 2089841,
      "sha256": "fffed0b60b56ea5afabbb0ad233fefb1634cdc5c036c4cd430adbc5685d4ed52"
    },
    "qualification": "221 whole Lean or Lean-text bodies and 78 source-specific historical events. Thirty distinct positive original identities remain scoped to exact original sources. Eleven Guard admissions have no separate official-object replay; full original Native127/128/local646 admissions and all failures/unentered/prepared records stay distinct. No current canonical Lean acceptance."
  },
  "authored": {
    "index": {
      "bytes": 12093,
      "sha256": "8f6c41a83fd495c2642cd3bd21828aae41ced5c70213379331a80b800a91c61d",
      "git_blob": "d0869c8cdc19e9b8cd7da3f8edba2508f56167e7"
    },
    "english": {
      "new_complete_pairs": 7,
      "spans": 241,
      "pairs": {
        "git_blob": "733c23a9574ffa4bfa513ac9ada266bc8a8e802a",
        "bytes": 154240,
        "sha256": "50c35e5f28a37c88e4811777c6378d51b879813673fdfe0fdecba7c5cdd900ee"
      },
      "builder": {
        "git_blob": "22967a7f7252b191850edcd13367e6ff4401ba9e",
        "bytes": 5400
      },
      "reused_companions": [
        "The normalized 72c0 sibling English header is being rebound by Union; do not duplicate or select its old header.",
        "The ec752 historical reservation retains its existing complete 9456423376002fd145386830dfbba749c73949ea English companion."
      ]
    },
    "guides": {
      "subject_guides": 13,
      "central_guides": 2,
      "proof": {
        "git_blob": "d24edc7ee330f9f074b622bdc9e52c05bbf0ee66",
        "bytes": 42731,
        "sha256": "e39dc8bcc28990d67262e5be72ee0d9ae3866922685f1c58f958e290f6fadb42"
      }
    },
    "resolver": {
      "map": {
        "git_blob": "4e40196b7c41a4fb64f422640440148c917be028",
        "bytes": 2151562,
        "sha256": "f2e7581947bfc83c67695e08128e682ce92e84652ca791dbbc742cd40790e7fe"
      },
      "builder": {
        "git_blob": "b8d4df825036aa2440ab7b97a4ba2360fc0fb455",
        "bytes": 4178
      },
      "inverse": {
        "git_blob": "441272e515c04d79c30336e5f6fc84ff67230417",
        "bytes": 548
      },
      "restore_py": {
        "git_blob": "5d0d412537742d6c11b917e11af8da2a409fefb1",
        "bytes": 7552,
        "sha256": "f3d9452fad8657603978842b512a39d65c70e50e02822637c5453cd10fbec169"
      },
      "python_executed": false,
      "qualification": "Complete exact 4,409 version correspondence and original-version byte inverse. Optional explicit single-file copy is outside the repository into a new directory; it is not a complete mathematical reproduction package."
    }
  },
  "separate_metadata_proposals": {
    "language": {
      "git_blob": "98a66be49f2445ae3326b3154bc8de78f447ef3f",
      "bytes": 5266,
      "sha256": "9314482a9209e48db820e8538e5b7a57f4711585396baa5408b192d3f1c477c0"
    },
    "authoritative_backlog": {
      "git_blob": "014bc305404f2f9f52621efc790e0652c43677b8",
      "bytes": 32533,
      "sha256": "a0f108234e57e6d998e2bd1a85b40c20b8fe9c1465150083e296d49837863667"
    },
    "qualification": "Inert complete proposed bodies only. Both require the revised preceding language/backlog beforeimage and a separate exact modification owner; no old superseded metadata pin is selected."
  },
  "schema_context_gap": {
    "whole18body_pack": {
      "git_blob": "689103dcbfba41d464ad97cba1b636d7a9623613",
      "bytes": 2757147,
      "sha256": "39f6159afde6063ca7a4739b5d940f3296ce41d2e8b96a6237191cfe0dd4046a"
    },
    "explicit_context_proposal": {
      "git_blob": "5a8076ac8e48be8e47be32d8c73ad4cfc26aa1c9",
      "bytes": 42869,
      "sha256": "eaef9514c1eb3aa47f88ef006fc89102f5a4f325233c9174f8cc6c598e4faf82"
    },
    "counts": {
      "bodies": 18,
      "original_occurrences": 27,
      "new_content_origins": 16,
      "preceding_alias_joins": 2
    },
    "status": "NARROW_ADDITIVE_SCHEMA_ADAPTER_ASSIGNED_NOT_YET_SEALED",
    "owner": "/root/recovery_source_review",
    "integration_owner": "/root",
    "qualification": "Existing Native43 dispatch stays literal. Manifest roles are not hidden by normalized filenames. New exact Guard/FFBA schema validation and positive/negative cases remain required; no blanket exclusion or native-credit transfer."
  },
  "final_composition": {
    "parent": null,
    "target": null,
    "existing_aliases": 324,
    "preceding_intake_aliases": 211,
    "own_additions": 2071,
    "prospective_total_if_preceding_105175_is_proved": 107246,
    "qualification": "Derived count only. All actual parent memberships, collision refusal, complete forward/inverse ancestor trees, protected native roots and actual independent review remain required."
  },
  "ownership": {
    "physical_intake": "/root/recovery_source_review",
    "preceding_normalized_intake": "/root/union_lean_inputs",
    "capacity": "/root/intake_actual_review",
    "adoption_refs_main": "/root"
  },
  "remaining": [
    "Obtain exact normalized preceding candidate and revised metadata bodies",
    "Prove all 535 aliases in the actual final parent; merge the already materialized overlay with complete changed ancestors and inverse",
    "Seal complete A table/SOURCE/ACTUAL and independent review for the full repository candidate",
    "Complete the explicit schema/context adapter and unchanged public validation",
    "Separately apply language/backlog proposals with complete before/after owner evidence",
    "Complete generated catalog/reference/preservation/native gates and Root main publication"
  ],
  "original_actions_requests": 0,
  "ref_updates": 0,
  "current_serotine_lease": null,
  "completed_main": false,
  "native_acceptance": false
}
