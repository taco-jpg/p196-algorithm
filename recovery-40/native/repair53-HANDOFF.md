{
  "schema": "p196.public-native.compile0-repair.HANDOFF.v1",
  "status": "READY_FOR_INDEPENDENT_SOURCE_REVIEW",
  "repository": "taco-jpg/p196-algorithm",
  "SOURCE": {
    "bytes": 3187686,
    "sha256": "f318567256097fc0d7178154bc89e98192b298f496a0628e6b8a93b78a879537",
    "git_blob": "62c4a604c4c62e4625903b5c05fc67377759e0c1"
  },
  "INDEX": {
    "bytes": 24619,
    "sha256": "dc368bd4e0611f5411ddd3f9c991c9b8cf0217c44f08d1bfb97de1161c9a4f9f",
    "git_blob": "f1422273c86cded8a697b7dd16b692848e844f79"
  },
  "checker": {
    "bytes": 7820,
    "sha256": "b057baa6c6f338bb927708022f85bde5f5c4fa825319ff480b1c5a68c25e36f1",
    "git_blob": "0fd63599cdb40e55e9f662002d401f31f8947604"
  },
  "expected_result": {
    "bytes": 233765,
    "sha256": "66a5489a307e3ba7b747b9a8f3939eca1948b0a164310c6d87c32b0ce679eee0",
    "git_blob": "acf2723df9de0d13a99a2778afda79014e87c76d"
  },
  "invocation": "new Function(checkerRaw)()(H, SOURCEraw)",
  "source_verification": {
    "conditions": 1897,
    "qualified_JS_models": 8,
    "files": 53,
    "whole_before_after_pairs": 53,
    "spans": 197,
    "all_afterimages_CREATE_acknowledged_and_whole_readback": true
  },
  "diagnostic_scope": {
    "original_run": 52965816538,
    "compile0_job": 163989507708,
    "original_errors": 203,
    "lint": 199,
    "deterministic_heartbeat": 4,
    "exact_diagnosis": {
      "git_blob": "e9da512df16f676ef95958e4b9808dd635e3297c",
      "bytes": 237186,
      "sha256": "4e3f1db16c60be6f967bd9d46a4db0e28e7084583b1302cf9fa5f71082fc3513"
    }
  },
  "changes": {
    "simp": {
      "target_closed": 69,
      "hypothesis_hz": 1
    },
    "deprecated_aliases": 3,
    "unused_public_parameters": 101,
    "public_declarations_retaining_all_named_binders": 94,
    "unused_private_parameters_alpha_renamed": 12,
    "local_alpha_renames": 11,
    "existing_section_instance_retained_explicitly_for_two_theorems": true,
    "NoGoRAA": {
      "declaration": "local_fold_step",
      "change": "A single set_option maxHeartbeats 800000 in before this declaration; complete theorem proof and all other code literal.",
      "observed_call_seconds": 46.376206,
      "prior_effective_heartbeats": 200000,
      "finite_proposal_only": true
    }
  },
  "unchanged": {
    "public_theorem_names": true,
    "canonical_paths": true,
    "public_parameter_order_and_return_type_syntax": true,
    "historical_original_bytes": true,
    "imports": true,
    "printed_axiom_audits": true,
    "warningAsError": true,
    "compiler_flags": true,
    "per_module_bytes": 8589934592,
    "per_module_seconds": 1200
  },
  "required_fresh_native": {
    "compile_and_review_all_current_changed_sources_and_transitive_dependencies": true,
    "official_same_object_replays": 7492,
    "all_five_audits": true,
    "no_inherited_changed_module_credit": true
  },
  "other_original_shards": {
    "terminal_observation": {
      "bytes": 5789,
      "sha256": "7a11d66bbb94c68249434cdf5d4172d9e308605c4493dba246af4b9405ae000c",
      "git_blob": "28836d46c091a8693fbe8f100501fac88777c292"
    },
    "latest_once_only_log_ledger": {
      "bytes": 33372,
      "sha256": "4f2fcab3daeda67e95a8501542c6236ac769e757c6530ed1080a2874520fda43",
      "git_blob": "3a9af0b3404675e7535c5e90f3da3a9865d9cf5a"
    },
    "compile1_original_LOG": {
      "bytes": 40037,
      "sha256": "41f0599813363fddc7b58d065ab286ae592822360cbed1d99966c06f9584ec0f",
      "git_blob": "e08ffaf0954bc3d3ce666a66a5f44edc93b1de81"
    },
    "compile2_original_LOG": {
      "bytes": 37831,
      "sha256": "0f06384262600030309a333c52a0004f678f804cc5505f9ca74382ae19618edf",
      "git_blob": "a4fd778854e0f59c3ddb23b6acc5232b692e329c"
    },
    "compile3_original_LOG": {
      "bytes": 41178,
      "sha256": "b930cfaf7855ba5c994554967dac6c6f5c057dd1c4f311da86e40c9f03d5765c",
      "git_blob": "451fb0f5fbf9a3e6698ebe954fe41177a835e9a1"
    },
    "final_job_skipped": true,
    "remaining_small_diagnostic_ZIPs": 0,
    "qualification": "Their child failures are not inferred from compile0. Root requested a separate exact three-artifact DATA recovery before a fresh full native run."
  },
  "history": "The author key-order observer refusal, separate simp-at-hz refusal, exact source corrections and explicit return parentheses remain in the complete author-observations role. No failed Lean repair model or successful compilation is invented.",
  "runtime_result": null,
  "Root_adoption": null,
  "physical_commit": null,
  "execution_grant": null,
  "ref_publication": null
}
