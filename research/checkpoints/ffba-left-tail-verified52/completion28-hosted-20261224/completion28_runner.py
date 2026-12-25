#!/usr/bin/env python3
"""Reuse exact417; check 23 pending sources and45 endpoints."""
import argparse,copy,hashlib,importlib.util,json,os
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
INTAKE_DIR = HERE.parent/"accepted417-intake-controls-20261224"
INTAKE_ADAPTER_SHA = "7f67f5d6b48230fc13f41e01a844c2e9351c4f75f5b7ab6cf15324a5d857e563"
INTAKE_REVIEW_SHA = "ebcbbccf648b1f4954b31087b9c18759106d9226614ca4a12960de37a3f2a1ba"
SOURCE_REVIEW_SHA = "0c8dd4528f23ede926410579af21926f493ee6be91591044206d79d934957948"
MANIFEST_SHA = "09eaea52b8472ea8c9db7b4123b914b4375e1a4740e67ac260c94edd305a6063"
REGISTRY_SHA = "35986874810070b9bcf297b4e59e734e2333a51dc4b967690e44129e4683a107"
SOURCE_TREE_BINDING_SHA = "76473aa7aa0f22de86587ad18e72160694d73ed228ab4adfe208fff7fd6e673d"
SOURCE_COMMIT = "595db9639fe44cd151e6904efcdc3bb32bf312dc"
SOURCE_TREE = "342a66348fc7d7798fc17fa00b80f7bf0e4b0380"
SOURCE_PREFIX = "research/checkpoints/ffba-left-tail-verified52/completion28-source-20261224"
ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 417,23,45
ACCEPTED_CONTEXT = json.loads("{\"accepted417_core_sha256\":\"7ed8122b101ee12f2a504d6abf3ce4144f3194ac23ce1d714577052116246172\",\"all_selected_proof_checks\":\"PENDING\",\"checker_calls\":0,\"compiler_calls\":0,\"completion27\":{\"new_original_endpoint_audits\":48,\"new_original_passes\":23,\"original_artifact\":17825720970,\"original_artifact_bytes\":302139741,\"original_artifact_sha256\":\"23eb5cb6243161729e3d0948132e9657baa770ecaf88a3bf86c30c589acdd3c4\",\"original_blocked_modules\":3,\"original_failed_modules\":2,\"original_gate_sha256\":\"cb5c1437f3f946fe187eb7176b45469452cfc617bd0a7d3937b3f11477a1f020\",\"original_job\":159903643805,\"original_run\":51725989712,\"previous_accepted_count\":394,\"root_original_validation_review_sha256\":\"cf0f6585a9b1e4035550d8b9d039f901b2e625c551c1ce125df30bcb669e0472\",\"whole_original_gate_passed\":false},\"metadata_execution_context\":\"CLOUD_V8_TEXT_ONLY_NATIVE_ENVIRONMENT_OFFLINE\",\"native_prepare_calls\":0,\"native_read_intake_calls\":0,\"numeric_queries\":0}")
TARGET_SCOPE = json.loads("{\"accepted23_selected\":0,\"current_B_ten_and_B_twelve_one_rows_retained\":true,\"newer_phase23_correlated_heads_pair_excluded\":true,\"no_complete_P196_decision_claimed\":true,\"remaining_completion27_targets\":5,\"repaired_actual_failures\":2,\"reviewed_new_sources\":18,\"reviewed_preventive_new_sources\":1,\"same_original_returning_family\":true,\"unchanged_blocked_targets\":3,\"word_only_lemmas_do_not_assert_physical_return_existence\":true}")
REVIEWED_TARGET_ROWS = json.loads("[{\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseFourteenSecondPullback.phase14_head_fourteen_second_pullback\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenSecondPullback\",\"provenance\":{\"original_activation_commit\":\"3fb694b56e9be4da66997ac0101216a537a6b74a\",\"original_builder_receipt_sha256\":\"746168c21b894b0ea1652aa736d16f0e7ca001fa6d577909a74c3853d6cee9b2\",\"original_completion27_status\":\"FAILED_NOT_ACCEPTED\",\"original_gate_sha256\":\"cb5c1437f3f946fe187eb7176b45469452cfc617bd0a7d3937b3f11477a1f020\",\"original_module_origin\":{\"origin\":{\"author_original_path\":\"/tmp/p196_phase14_fourteen_exclusion_candidate/support/RootEightPhaseFourteenSecondPullback.lean\",\"current_source_sha256\":\"8ef2fedf9d271c941b628f5fb257738900e09c8332183995c239d570bcd6c709\",\"review_source_locators\":{\"second\":{\"original_path\":\"/workspace/scratch/ffba608bf883/provenance/phase14_second_pullback_static_review_8ef2_d804/review.json\",\"ref\":null,\"sha256\":\"127a0d2e7c147f52973cc8dff484399d537da3256f51ca14c3eebdf117290fd5\"}}},\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_packet_commit\":\"a7dd5ce4580085ee7643b25496d6382800ebe9ab\",\"original_source_sha256\":\"8ef2fedf9d271c941b628f5fb257738900e09c8332183995c239d570bcd6c709\",\"repair_origin\":{\"commit\":\"99bb506f2c51ae0340016c580e785e2b6f84435f\",\"independent_review_sha256\":\"3d345dc8460ec804e8bad7cbb8a09871316839981936b0dfd66eb9bed43db80c\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/completion27-second-pullback-proof-repair-20261224/RootEightPhaseFourteenSecondPullback.lean\"},\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFourteenSecondPullback.lean.txt\",\"source_sha256\":\"1397868bc6892b84b09763d9e2ce24a3828660531866223dafb5ccadec21494b\",\"source_utf8_bytes\":6467,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFourteenSecondPullback.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseFifteenNineteenHead.phase15_nineteen_heads\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadPullback\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseSeventeenHeadSupport\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineteenHeadCoupling\",\"provenance\":{\"original_activation_commit\":\"3fb694b56e9be4da66997ac0101216a537a6b74a\",\"original_builder_receipt_sha256\":\"46cc1a14415e0c8dfa8e9cccf15a3c00cf077d78553136b47d124238528d5bf8\",\"original_completion27_status\":\"FAILED_NOT_ACCEPTED\",\"original_gate_sha256\":\"cb5c1437f3f946fe187eb7176b45469452cfc617bd0a7d3937b3f11477a1f020\",\"original_module_origin\":{\"origin\":{\"author_original_path\":\"/tmp/p196_completion26_bhead_and_coupling_repair/preventive_coupling/RootEightPhaseFifteenNineteenHeadCoupling.lean\",\"current_source_sha256\":\"f3629129f7503f0bfdf3ef0734f722d026c234705177f789f6fa7a7faeebfdbe\",\"own_compile_failure_observed\":false,\"review_source_locators\":{\"cap_delta\":{\"original_path\":\"/workspace/scratch/ffba608bf883/provenance/completion26_let_carry_tail_static_review/cap_review.json\",\"ref\":null,\"sha256\":\"d17c33dad11028c7b7e4592e59e3a279e8468f60300d98cfaa0df5af36ec932a\"},\"coupling_original\":{\"original_path\":\"/workspace/scratch/ffba608bf883/provenance/phase15_nineteen_root_review_b079_ca677/review.json\",\"ref\":null,\"sha256\":\"c92aa30ea0e310e42abdbda46dd832d321ae819f65444992c93e0f7510737e08\"}}},\"scope\":\"reviewed_preventive_new_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_packet_commit\":\"a7dd5ce4580085ee7643b25496d6382800ebe9ab\",\"original_source_sha256\":\"f3629129f7503f0bfdf3ef0734f722d026c234705177f789f6fa7a7faeebfdbe\",\"repair_origin\":{\"commit\":\"019e81ac2a4c2feb018f8593b0b6619ae9762b45\",\"independent_review_sha256\":\"487ec8d425722292bdcacc7f3d0df648cb7d2367dacbed397a0ba917968e3f7f\",\"path\":\"research/checkpoints/ffba-left-tail-verified52/completion27-coupling-bounded-repair-20261224/RootEightPhaseFifteenNineteenHeadCoupling.lean\"},\"scope\":\"repaired_actual_failure\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenNineteenHeadCoupling.lean.txt\",\"source_sha256\":\"6383d3985b97f986f374c7e2923ecedfb1a18aeb6b6c89c09ca8ffd66331107d\",\"source_utf8_bytes\":10116,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenNineteenHeadCoupling.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase15_trace_head_coupling\",\"UniformCapLeftTailDynamics.returning_phase12_two_fifteen_nineteen_head_trace\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineteenHeadCoupling\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTailHead\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineteenHeadPhysical\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineteenHeadPhysical\",\"provenance\":{\"original_activation_commit\":\"3fb694b56e9be4da66997ac0101216a537a6b74a\",\"original_builder_receipt_sha256\":null,\"original_completion27_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_gate_sha256\":\"cb5c1437f3f946fe187eb7176b45469452cfc617bd0a7d3937b3f11477a1f020\",\"original_module_origin\":{\"origin\":{\"author_original_path\":\"/tmp/p196_phase14_fourteen_exclusion_candidate/support/RootEightPhaseFifteenNineteenHeadPhysical.lean\",\"current_source_sha256\":\"ca67710115da5c8dc1028b203a14a181d84774f0326fff60ea8d169643fa0b90\",\"review_source_locators\":{\"coupling_original\":{\"original_path\":\"/workspace/scratch/ffba608bf883/provenance/phase15_nineteen_root_review_b079_ca677/review.json\",\"ref\":null,\"sha256\":\"c92aa30ea0e310e42abdbda46dd832d321ae819f65444992c93e0f7510737e08\"}}},\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_packet_commit\":\"a7dd5ce4580085ee7643b25496d6382800ebe9ab\",\"original_source_sha256\":\"ca67710115da5c8dc1028b203a14a181d84774f0326fff60ea8d169643fa0b90\",\"scope\":\"unchanged_blocked_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenNineteenHeadPhysical.lean.txt\",\"source_sha256\":\"ca67710115da5c8dc1028b203a14a181d84774f0326fff60ea8d169643fa0b90\",\"source_utf8_bytes\":3331,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenNineteenHeadPhysical.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase15_head_fourteen_second\",\"UniformCapLeftTailDynamics.returning_phase12_two_head_fourteen_second\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenSecondPullback\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineteenHeadPhysical\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenFourteenSecondPhysical\",\"provenance\":{\"original_activation_commit\":\"3fb694b56e9be4da66997ac0101216a537a6b74a\",\"original_builder_receipt_sha256\":null,\"original_completion27_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_gate_sha256\":\"cb5c1437f3f946fe187eb7176b45469452cfc617bd0a7d3937b3f11477a1f020\",\"original_module_origin\":{\"origin\":{\"author_original_path\":\"/tmp/p196_phase14_fourteen_exclusion_candidate/support/RootEightPhaseFifteenFourteenSecondPhysical.lean\",\"current_source_sha256\":\"d8041115483797617f0d8327b018636ba44fa763ba7d4c4d76c98f919b558168\",\"review_source_locators\":{\"second\":{\"original_path\":\"/workspace/scratch/ffba608bf883/provenance/phase14_second_pullback_static_review_8ef2_d804/review.json\",\"ref\":null,\"sha256\":\"127a0d2e7c147f52973cc8dff484399d537da3256f51ca14c3eebdf117290fd5\"}}},\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_packet_commit\":\"a7dd5ce4580085ee7643b25496d6382800ebe9ab\",\"original_source_sha256\":\"d8041115483797617f0d8327b018636ba44fa763ba7d4c4d76c98f919b558168\",\"scope\":\"unchanged_blocked_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenFourteenSecondPhysical.lean.txt\",\"source_sha256\":\"d8041115483797617f0d8327b018636ba44fa763ba7d4c4d76c98f919b558168\",\"source_utf8_bytes\":3658,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenFourteenSecondPhysical.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase15_head_fourteen_rejected\",\"UniformCapLeftTailDynamics.returning_phase12_two_head_fourteen_excluded\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadFourteenReset\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenFourteenSecondPhysical\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadFourteenExclusion\",\"provenance\":{\"original_activation_commit\":\"3fb694b56e9be4da66997ac0101216a537a6b74a\",\"original_builder_receipt_sha256\":null,\"original_completion27_status\":\"BLOCKED_MISSING_ACCEPTED_IMPORTS\",\"original_gate_sha256\":\"cb5c1437f3f946fe187eb7176b45469452cfc617bd0a7d3937b3f11477a1f020\",\"original_module_origin\":{\"origin\":{\"author_original_path\":\"/tmp/p196_phase14_fourteen_exclusion_candidate/RootEightPhaseFifteenHeadFourteenExclusion.lean\",\"current_source_sha256\":\"1d1c5c03bdd2b254a45ae0fd987919c3c11cc86fd87557c5f74feb15794910cc\",\"review_source_locators\":{\"closure\":{\"original_path\":\"phase14-head-fourteen-exclusion-root-review-20261224/root_review.json\",\"ref\":\"a49e1e305c07741ea9a6c736e085b8a327758f9e\",\"sha256\":\"9bc104101e6aa79b890cceb7ef7cddf3d1008f8c8c8a4cd72b8be0a14973b5bf\"}}},\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"original_source_packet_commit\":\"a7dd5ce4580085ee7643b25496d6382800ebe9ab\",\"original_source_sha256\":\"1d1c5c03bdd2b254a45ae0fd987919c3c11cc86fd87557c5f74feb15794910cc\",\"scope\":\"unchanged_blocked_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenHeadFourteenExclusion.lean.txt\",\"source_sha256\":\"1d1c5c03bdd2b254a45ae0fd987919c3c11cc86fd87557c5f74feb15794910cc\",\"source_utf8_bytes\":4041,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenHeadFourteenExclusion.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseFifteenNineSecond.phase14_sixteen_head_nine_second\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineSecond\",\"provenance\":{\"author_group\":\"nine_bound\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/outside27-head-exclusions-reviewed-20261224/extension_manifest.json\",\"original_source_commit\":\"0175f2157cd8e5cc977e1646719f80b67292cbc2\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/outside27-head-exclusions-reviewed-20261224/nine_second/source/RootEightPhaseFifteenNineSecond.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenNineSecond.lean.txt\",\"source_sha256\":\"5d0c3d64926097f3c13c23ba4af7ea0247525c2aa7ff5f99181a366a70ed6dc4\",\"source_utf8_bytes\":9881,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenNineSecond.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase15_head_nine_second\",\"UniformCapLeftTailDynamics.returning_phase12_two_head_nine_second\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineSecond\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadFourteenExclusion\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineSecondPhysical\",\"provenance\":{\"author_group\":\"nine_bound\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/outside27-head-exclusions-reviewed-20261224/extension_manifest.json\",\"original_source_commit\":\"0175f2157cd8e5cc977e1646719f80b67292cbc2\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/outside27-head-exclusions-reviewed-20261224/nine_second/source/RootEightPhaseFifteenNineSecondPhysical.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenNineSecondPhysical.lean.txt\",\"source_sha256\":\"fc0a12c404f7881ee7807e180a9eee33fbdc237f63c1e61a0b7ee74654554c79\",\"source_utf8_bytes\":4673,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenNineSecondPhysical.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseFifteenNineLater.phase16_zero_nine_twenty_rejected\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyPrefix\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineLater\",\"provenance\":{\"author_group\":\"nine_bound\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/outside27-head-exclusions-reviewed-20261224/extension_manifest.json\",\"original_source_commit\":\"0175f2157cd8e5cc977e1646719f80b67292cbc2\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/outside27-head-exclusions-reviewed-20261224/nine_exclusion/source/RootEightPhaseFifteenNineLater.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenNineLater.lean.txt\",\"source_sha256\":\"22a23b3172f23dc4422800a15981655ad3dba264f1a248c1d5b2a4ac242113ec\",\"source_utf8_bytes\":9006,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenNineLater.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase15_head_nine_rejected\",\"UniformCapLeftTailDynamics.returning_phase12_two_heads_ten_twelve\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineLater\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineSecondPhysical\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadNineExclusion\",\"provenance\":{\"author_group\":\"nine_bound\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/outside27-head-exclusions-reviewed-20261224/extension_manifest.json\",\"original_source_commit\":\"0175f2157cd8e5cc977e1646719f80b67292cbc2\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/outside27-head-exclusions-reviewed-20261224/nine_exclusion/source/RootEightPhaseFifteenHeadNineExclusion.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenHeadNineExclusion.lean.txt\",\"source_sha256\":\"9f8a35315028165b6d4de808be431964e768705c60da76783c82030c8da81c7f\",\"source_utf8_bytes\":5263,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenHeadNineExclusion.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseTwelveSecondBound.phase12_head_two_six_second_bound\",\"UniformCapLeftTailDynamics.PhaseTwelveSecondBound.returning_phase12_two_thirteen_second_bound\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenEnds\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSecondBound\",\"provenance\":{\"author_group\":\"nine_bound\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/outside27-head-exclusions-reviewed-20261224/extension_manifest.json\",\"original_source_commit\":\"0175f2157cd8e5cc977e1646719f80b67292cbc2\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/outside27-head-exclusions-reviewed-20261224/phase12_bound/source/RootEightPhaseTwelveSecondBound.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwelveSecondBound.lean.txt\",\"source_sha256\":\"742c731862e2dda21e1b5ca49f6e495851aaca3205f2438514031488aab93279\",\"source_utf8_bytes\":3960,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwelveSecondBound.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseFifteenTwelveZero.phase16_twelve_zero_eighteen_rejected\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPrefix\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveZeroLater\",\"provenance\":{\"author_group\":\"twelve\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/phase15-twelve-zero-reviewed-20261224/source/manifest.json\",\"original_source_commit\":\"c14f2369c986dae6c357a8b9d3a755a45a8dae7c\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/phase15-twelve-zero-reviewed-20261224/source/RootEightPhaseFifteenTwelveZeroLater.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenTwelveZeroLater.lean.txt\",\"source_sha256\":\"80b892d23ae08e4c5a2b5a58f5c4e064925587d02589496659dc9dc3faed5f43\",\"source_utf8_bytes\":7320,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenTwelveZeroLater.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase15_head_twelve_zero_rejected\",\"UniformCapLeftTailDynamics.returning_phase12_two_phase19_head_thirteen\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveZeroLater\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadNineExclusion\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveZeroExclusion\",\"provenance\":{\"author_group\":\"twelve\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/phase15-twelve-zero-reviewed-20261224/source/manifest.json\",\"original_source_commit\":\"c14f2369c986dae6c357a8b9d3a755a45a8dae7c\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/phase15-twelve-zero-reviewed-20261224/source/RootEightPhaseFifteenTwelveZeroExclusion.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenTwelveZeroExclusion.lean.txt\",\"source_sha256\":\"47ba5b4022dc54ea491623ce5d466a860ef1cfa5d89d84b6d2c4a19c07b9b189\",\"source_utf8_bytes\":5838,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenTwelveZeroExclusion.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseFourteenHeadTenSecond.phase14_head_ten_second_states\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadTenSecond\",\"provenance\":{\"author_group\":\"ten\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/phase15-head-ten-second-reviewed-20261224/manifest.json\",\"original_source_commit\":\"af00559fa23bc4075934c7a6cf7730e589ad1735\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/phase15-head-ten-second-reviewed-20261224/RootEightPhaseFourteenHeadTenSecond.lean\",\"own_proof_execution_claimed\":false,\"preventive_proof_delta\":{\"changed_lines\":[38,52],\"current_source_sha256\":\"5adb4fc0be8184f9906110a798dc7cfe2082b4656948a703b1f8fb63ee8e7dbc\",\"independent_delta_review\":{\"blob\":\"90280da9d8ef4c74d31d0a581b9a3013badbfed3\",\"path\":\"reviews/headten_preventive_9a3ea879.json\",\"sha256\":\"9a3ea87999c184ac800882bc55ee7ebb75b8c5f43def634f8247b285244d2aa0\",\"status\":\"PASS_SOURCE_ONLY_TWO_SITE_DELTA\",\"utf8_bytes\":1103},\"original_selected_packet_subtree\":\"d2b8a81a4622178e7b1d40882740d49b619545ab\",\"original_source_sha256\":\"ccd31d700c8ec143ab13ec51f792a48d6826a644d472ca0cccc3b5e1f132394d\",\"own_compilation_failure_observed\":false,\"public_interface_unchanged\":true},\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFourteenHeadTenSecond.lean.txt\",\"source_sha256\":\"5adb4fc0be8184f9906110a798dc7cfe2082b4656948a703b1f8fb63ee8e7dbc\",\"source_utf8_bytes\":7812,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFourteenHeadTenSecond.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase15_head_ten_second\",\"UniformCapLeftTailDynamics.returning_phase12_two_head_ten_second\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadTenSecond\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadFourteenExclusion\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTenSecondPhysical\",\"provenance\":{\"author_group\":\"ten\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/phase15-head-ten-second-reviewed-20261224/manifest.json\",\"original_source_commit\":\"af00559fa23bc4075934c7a6cf7730e589ad1735\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/phase15-head-ten-second-reviewed-20261224/RootEightPhaseFifteenHeadTenSecondPhysical.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenHeadTenSecondPhysical.lean.txt\",\"source_sha256\":\"f7741a64149b241241bc7c49730e2bdea9381025010f2a9569ffc80f3d76eb89\",\"source_utf8_bytes\":3564,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseFifteenHeadTenSecondPhysical.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseThirtyTwoPrefix.phase31_four_prefix\",\"UniformCapLeftTailDynamics.PhaseThirtyTwoPrefix.phase32_eight_prefix\",\"UniformCapLeftTailDynamics.PhaseThirtyTwoPrefix.phase33_sixteen_prefix\",\"UniformCapLeftTailDynamics.PhaseThirtyTwoPrefix.phase34_fourteen_prefix\",\"UniformCapLeftTailDynamics.PhaseThirtyTwoPrefix.phase35_ten_prefix\",\"UniformCapLeftTailDynamics.PhaseThirtyTwoPrefix.phase36_two_prefix\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwelvePrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPrefix\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoPrefix\",\"provenance\":{\"author_group\":\"extension\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/extension_manifest.json\",\"original_source_commit\":\"d666703647025f2703ddc8c30a04270fe161d268\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/RootEightPhaseThirtyTwoPrefix.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyTwoPrefix.lean.txt\",\"source_sha256\":\"8ab38cdb66eb4e509186a51ad7d6baaf685f00f34703198fe8256c707b51e3c7\",\"source_utf8_bytes\":12666,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyTwoPrefix.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.PhaseThirtyEightPrefix.phase37_four_prefix\"],\"imports\":[\"P196.UniformCapGluing.Core\",\"P196.N152CarrySeparation.NeutralRunInverse\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightPrefix\",\"provenance\":{\"author_group\":\"extension\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/extension_manifest.json\",\"original_source_commit\":\"d666703647025f2703ddc8c30a04270fe161d268\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/RootEightPhaseThirtyEightPrefix.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyEightPrefix.lean.txt\",\"source_sha256\":\"ca0d32deebabdc75a32ddae3d1126515c66a643c9acdcd29f4754db850dc714c\",\"source_utf8_bytes\":4055,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyEightPrefix.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.returning_phase31_thirty_eight_trace\",\"UniformCapLeftTailDynamics.returning_phase12_two_thirty_eight_trace\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenHeads\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightPhysical\",\"provenance\":{\"author_group\":\"extension\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/extension_manifest.json\",\"original_source_commit\":\"d666703647025f2703ddc8c30a04270fe161d268\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/RootEightPhaseThirtyEightPhysical.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyEightPhysical.lean.txt\",\"source_sha256\":\"94117a175084b2836e133cf95bd396b263dac7fcef6babc99fceab44be8dca8a\",\"source_utf8_bytes\":5244,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyEightPhysical.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.phase32_prefix_head_le_thirteen\",\"UniformCapLeftTailDynamics.phase36_head_eight_pullback\",\"UniformCapLeftTailDynamics.phase34_head_two_seven_pullback\",\"UniformCapLeftTailDynamics.phase34_thirty_six_head_states\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveHeads\",\"provenance\":{\"author_group\":\"extension\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/extension_manifest.json\",\"original_source_commit\":\"d666703647025f2703ddc8c30a04270fe161d268\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/RootEightPhaseThirtyFiveHeads.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyFiveHeads.lean.txt\",\"source_sha256\":\"054612b9fc7a555e2e7d235d2252ca6000ef7c78d535fd680ce8cb47a8ead6c0\",\"source_utf8_bytes\":8960,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyFiveHeads.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.phase31_thirty_eight_head_states\",\"UniformCapLeftTailDynamics.returning_phase12_two_phase33_head_states\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightPhysical\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveHeads\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveHeadPhysical\",\"provenance\":{\"author_group\":\"extension\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/extension_manifest.json\",\"original_source_commit\":\"d666703647025f2703ddc8c30a04270fe161d268\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/RootEightPhaseThirtyFiveHeadPhysical.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyFiveHeadPhysical.lean.txt\",\"source_sha256\":\"96e3d4c6a91e1248b6d4b66b094f12b4c95af0173cbb71bc79ae1ac5baa7067b\",\"source_utf8_bytes\":2799,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyFiveHeadPhysical.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.phase32_nine_ten_twelve_head_pullback\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoPrefix\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeads\",\"provenance\":{\"author_group\":\"extension\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/extension_manifest.json\",\"original_source_commit\":\"d666703647025f2703ddc8c30a04270fe161d268\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/RootEightPhaseThirtyOneHeads.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyOneHeads.lean.txt\",\"source_sha256\":\"0b41fed91ce9818a466421f40cfcb80b4912f495ee266ae4b0abb8eb0f19e970\",\"source_utf8_bytes\":4657,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyOneHeads.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.phase31_thirty_eight_first_head_states\",\"UniformCapLeftTailDynamics.returning_phase12_two_phase31_head_states\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeads\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveHeadPhysical\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeadPhysical\",\"provenance\":{\"author_group\":\"extension\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/extension_manifest.json\",\"original_source_commit\":\"d666703647025f2703ddc8c30a04270fe161d268\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/phase31-thirty-eight-reviewed-extension-20261224/RootEightPhaseThirtyOneHeadPhysical.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyOneHeadPhysical.lean.txt\",\"source_sha256\":\"b1711c2700a1306922a8ab5be8539839205da611fe2266a7f44b7aaf23847c56\",\"source_utf8_bytes\":2919,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseThirtyOneHeadPhysical.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.phase30_nine_tail_head_lower\",\"UniformCapLeftTailDynamics.phase28_nine_second_upper\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeads\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineEdges\",\"provenance\":{\"author_group\":\"q29\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/phase29-nine-head-exclusion-source-20261224/manifest.json\",\"original_source_commit\":\"c0ba6920f6b1d5d622504b239d8946628ba3e16e\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/phase29-nine-head-exclusion-source-20261224/RootEightPhaseTwentyNineNineEdges.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineNineEdges.lean.txt\",\"source_sha256\":\"632e27805746574655c881d138b65e82051c3572f0879404157edbf691ca2f56\",\"source_utf8_bytes\":7329,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineNineEdges.lean\"},{\"endpoints\":[\"UniformCapLeftTailDynamics.phase29_nine_fourteen_second_lower\",\"UniformCapLeftTailDynamics.phase29_nine_head_excluded\",\"UniformCapLeftTailDynamics.returning_phase12_two_phase29_nine_excluded\"],\"imports\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineEdges\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeadPhysical\"],\"module\":\"P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineExclusion\",\"provenance\":{\"author_group\":\"q29\",\"original_manifest_path\":\"research/checkpoints/ffba-left-tail-verified52/phase29-nine-head-exclusion-source-20261224/manifest.json\",\"original_source_commit\":\"c0ba6920f6b1d5d622504b239d8946628ba3e16e\",\"original_source_path\":\"research/checkpoints/ffba-left-tail-verified52/phase29-nine-head-exclusion-source-20261224/RootEightPhaseTwentyNineNineExclusion.lean\",\"own_proof_execution_claimed\":false,\"scope\":\"new_reviewed_same_Q_or_word_source\",\"status\":\"SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING\"},\"source_path\":\"source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineNineExclusion.lean.txt\",\"source_sha256\":\"c504e25ea71b21f663d3a16faed17732e2c7a668c4f482eddd4bf7f8a10c66cc\",\"source_utf8_bytes\":6288,\"target_source_path\":\"P196/UniformCapLeftTailDynamics/RootEightPhaseTwentyNineNineExclusion.lean\"}]")

def load_intake():
    path = INTAKE_DIR/"intake_reuse417.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != INTAKE_ADAPTER_SHA:
        raise ValueError("Reviewed417 adapter differs")
    spec = importlib.util.spec_from_file_location("p196_completion28_intake",path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

intake_adapter = load_intake()
helpers = intake_adapter.helpers
original = helpers.original
sha,digest,require,pinned = helpers.sha,helpers.digest,helpers.require,helpers.pinned
put,atomic_json,timestamp = helpers.put,helpers.atomic_json,helpers.timestamp
load_python,validate_imports = helpers.load_python,helpers.validate_imports
check_sources,check_objects = helpers.check_sources,helpers.check_objects
run_process,parse_axioms,ALLOWED_AXIOMS = helpers.run_process,helpers.parse_axioms,helpers.ALLOWED_AXIOMS
BUILD_SHA,PARSER_SHA = helpers.BUILD_SHA,helpers.PARSER_SHA
LEAN_SHA,CHECKER_SHA,LIMITS = helpers.LEAN_SHA,helpers.CHECKER_SHA,helpers.LIMITS
PRIOR_GATE_SHA = intake_adapter.GATE_SHA
retain_builder_record,quarantine_target = helpers.retain_builder_record,helpers.quarantine_target

def reviews():
    s = json.loads(pinned(HERE/"source_interface_review.json",SOURCE_REVIEW_SHA))
    r = json.loads(pinned(HERE/"intake_independent_review.json",INTAKE_REVIEW_SHA))
    require(s["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and s["manifest_sha256"] == MANIFEST_SHA and s["registry_sha256"] == REGISTRY_SHA
            and s["accepted417_core_sha256"] == intake_adapter.CORE417_SHA
            and s["scope"] == TARGET_SCOPE
            and s["accepted_context"] == ACCEPTED_CONTEXT
            and len(s["source_bindings"]) == NEW_MODULES
            and sum(len(row["endpoints"]) for row in s["source_bindings"]) == NEW_ENDPOINTS,"Source review differs")
    require(r["status"] == "PASS_STATIC_INTAKE_AND_HOSTED_DATA_VALIDATION"
            and r["pins"]["intake_adapter_sha256"] == INTAKE_ADAPTER_SHA
            and r["pins"]["accepted417_core_sha256"] == intake_adapter.CORE417_SHA
            and r["original_evidence"]["gate_sha256"] == PRIOR_GATE_SHA
            and r["pins"]["config_sha256"] == intake_adapter.CONFIG_SHA
            and r["pins"]["original_bindings_sha256"] == "788a80a4cb9b3051394bd5a43a8eee7eb526f8521f2062295a2a093fe07b9b5a",
            "Reuse review differs")
    b = json.loads(pinned(HERE/"source_tree_binding.json",SOURCE_TREE_BINDING_SHA))
    require(b["status"] == "ALL122_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and b["source_commit"] == SOURCE_COMMIT and b["actual_tree"] == SOURCE_TREE
            and b["source_prefix"] == SOURCE_PREFIX
            and b["parents"] == ["7dc44ba34788b2376e63f238a17928f7259adee6"]
            and b["base_tree"] == "05d84e928a46d6047c30c7fa82943ce5bce65ba3"
            and b["manifest_sha256"] == MANIFEST_SHA and b["registry_sha256"] == REGISTRY_SHA
            and b["aggregate_review_sha256"] == SOURCE_REVIEW_SHA
            and b["accepted417_core_sha256"] == intake_adapter.CORE417_SHA
            and b["accepted_pairs"] == ACCEPTED_COUNT
            and b["new_module_count"] == NEW_MODULES
            and b["new_endpoint_audit_count"] == NEW_ENDPOINTS
            and b["new_registry_roots"] == 4 and b["accepted_direct_dependencies"] == 15
            and b["frozen_file_count"] == len(b["actual_tree_file_readbacks"]) == 122
            and sum(f["utf8_bytes"] for f in b["actual_tree_file_readbacks"]) == b["frozen_utf8_bytes"] == 1456113
            and len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 122
            and all(f["exact"] is True for f in b["actual_tree_file_readbacks"])
            and b["commit_parent_and_tree_fetched_exactly"] is True
            and b["branch_or_ref_updated"] is False
            and b["schema"] == "p196-completion28-source-immutable-tree-binding/v1"
            and all(b[key] == 0 for key in ["accepted_modules_selected","compiler_calls",
                "checker_calls","numeric_queries","intake_calls","accepted_object_reads","accepted_proof_reruns"])
            and b["source_frozen_bytes_modified"] is False
            and b["all_selected_proof_checks"] == "PENDING"
            and b["math_credit"] == "Source/interface transport and exact immutable content binding only; no new proof acceptance."
            and s["p196_decided"] is False,"Immutable source tree binding differs")
    return s,r

def target_rows(target,registry,accepted):
    review,_ = reviews()
    require(target["schema"] == "p196-source-only-completion28-v1"
            and target["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and target["accepted_count"] == ACCEPTED_COUNT
            and target["new_module_count"] == len(target["targets"]) == NEW_MODULES
            and target["endpoint_audit_count"] == NEW_ENDPOINTS
            and target["total_module_count"] == ACCEPTED_COUNT+NEW_MODULES,"Cohort scope differs")
    require(target["accepted_context"] == ACCEPTED_CONTEXT,"Original acceptance lineage differs")
    require(target["scope"] == TARGET_SCOPE,"Mathematical boundary differs")
    by_name = {r["module"]:r for r in accepted}
    require(len(accepted) == len(by_name) == ACCEPTED_COUNT,"Accepted count differs")
    direct = target["accepted_direct_dependencies"]
    require(direct == review["accepted_direct_dependencies"] and len(direct) == 15,
            "Reviewed direct boundary differs")
    for row in direct:
        require(row["module"] in by_name and all(row[k] == by_name[row["module"]][k]
            for k in ["module","source_sha256","object_sha256","imports"]),
            "Accepted dependency tuple differs")
    names = set(by_name)
    rows,endpoints = copy.deepcopy(target["targets"]),[]
    for row in rows:
        name = row["module"]
        require(original.MODULE_RE.fullmatch(name) and name not in names
                and row["target_source_path"] == name.replace(".","/")+".lean"
                and row["source_path"] == "source_text/"+row["target_source_path"]+".txt",
                "New target path/name differs")
        require(all(not d.startswith("P196.") or d in names for d in row["imports"]),
                "New source dependency order differs")
        require(row["endpoints"] and all(original.MODULE_RE.fullmatch(e)
                for e in row["endpoints"]),"Invalid registered endpoint")
        names.add(name)
        endpoints.extend(row["endpoints"])
    reviewed_projection = [dict({k:r[k] for k in ["module","source_sha256",
        "source_utf8_bytes","imports","endpoints"]},scope=r["provenance"]["scope"]) for r in rows]
    require(rows == REVIEWED_TARGET_ROWS and reviewed_projection == review["source_bindings"],
            "Reviewed sources or full frozen provenance differ")
    needed = {d for row in rows for d in row["imports"] if d in by_name}
    require(needed == {r["module"] for r in direct},"Direct dependency set differs")
    require(set(registry) == {"Completion28"},"Unexpected registry group")
    entry = registry["Completion28"]
    require(entry["modules"] == [r["module"] for r in rows] and entry["endpoints"] == endpoints
            and len(endpoints) == len(set(endpoints)) == NEW_ENDPOINTS
            and entry["endpoint_modules"] == {e:r["module"] for r in rows for e in r["endpoints"]}
            and len(names) == ACCEPTED_COUNT+NEW_MODULES,"Exact45 registry differs")
    return rows

def plan_binding(work):
    return {"schema":"p196-exact417-completion28-plan/v1",
        "status":"PREPARED_NO_PROOF_EXECUTION","work":str(work),"root":str(work/"lean"),
        "controller_sha256":sha(__file__),"intake_adapter_sha256":INTAKE_ADAPTER_SHA,
        "core417_sha256":intake_adapter.CORE417_SHA,"prior_gate_receipt_sha256":PRIOR_GATE_SHA,
        "reuse_cohort_binding_sha256":intake_adapter.CONFIG_SHA,
        "completion27_original_bindings_sha256":"788a80a4cb9b3051394bd5a43a8eee7eb526f8521f2062295a2a093fe07b9b5a",
        "prior_artifact_id":intake_adapter.ARTIFACT_ID,"prior_artifact_sha256":intake_adapter.ARTIFACT_SHA,
        "target_manifest_sha256":MANIFEST_SHA,"registry_sha256":REGISTRY_SHA,
        "source_interface_review_sha256":SOURCE_REVIEW_SHA,"intake_review_sha256":INTAKE_REVIEW_SHA,
        "source_tree_binding_sha256":SOURCE_TREE_BINDING_SHA,
        "source_commit":SOURCE_COMMIT,"source_tree":SOURCE_TREE,
        "trusted_build_sha256":BUILD_SHA,"accepted_to_restore":[],
        "accepted_source_compilations":0,"accepted_object_replays":0,"limits":LIMITS,
        "new_modules":NEW_MODULES,"new_endpoints":NEW_ENDPOINTS}

def prepare(args):
    work,package = Path(args.work).resolve(),Path(args.target_package).resolve()
    for frozen in [HERE,INTAKE_DIR,package]:
        require(work != frozen and work not in frozen.parents and frozen not in work.parents,
                "Fresh work overlaps frozen inputs")
    target_raw = pinned(package/"manifest.json",MANIFEST_SHA)
    registry_raw = pinned(package/"registry.json",REGISTRY_SHA)
    target,registry = json.loads(target_raw),json.loads(registry_raw)
    reviews()
    lean,checker = Path(args.lean).resolve(),Path(args.checker).resolve()
    require(sha(lean) == LEAN_SHA and sha(checker) == CHECKER_SHA,"Pinned tools differ")
    intake_adapter.prepare(SimpleNamespace(artifact=args.prior_artifact,work=str(work)))
    put(work/"reuse_prepare_status.json",(work/"prepare_status.json").read_bytes())
    intake_sha = sha(work/"intake.json")
    accepted = intake_adapter.read_intake(work,intake_sha)
    rows = target_rows(target,registry,accepted)
    root = work/"lean"
    parser = load_python(work/"evidence"/intake_adapter.PARSER_RELATIVE,PARSER_SHA,"p196_completion28_parser")
    for row in rows:
        raw = pinned(original.safe_path(package,row["source_path"]),row["source_sha256"])
        require(len(raw) == row["source_utf8_bytes"],"New source byte count differs")
        validate_imports(parser,raw,row["imports"],new=True)
        put(root/row["target_source_path"],raw)
    for name,raw in [("target_manifest.json",target_raw),("registry.json",registry_raw),
            ("source_interface_review.json",pinned(HERE/"source_interface_review.json",SOURCE_REVIEW_SHA)),
            ("intake_independent_review.json",pinned(HERE/"intake_independent_review.json",INTAKE_REVIEW_SHA)),
            ("source_tree_binding.json",pinned(HERE/"source_tree_binding.json",SOURCE_TREE_BINDING_SHA))]:
        put(work/"evidence"/name,raw)
    plan = dict(plan_binding(work),created_utc=timestamp(),intake_receipt_sha256=intake_sha,
        accepted=accepted,new_targets=rows,
        tools={"lean":str(lean),"lean_sha256":LEAN_SHA,"checker":str(checker),"checker_sha256":CHECKER_SHA})
    atomic_json(work/"plan.json",plan)
    check_sources(root,plan)
    check_objects(root,{r["module"]:r["object_sha256"] for r in accepted})
    atomic_json(work/"prepare_status.json",{"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":sha(work/"plan.json"),"intake_receipt_sha256":intake_sha,
        "exact_reused_pairs":ACCEPTED_COUNT,"accepted_to_compile":0,"accepted_replays":0,
        "new_modules":NEW_MODULES,"new_endpoints":NEW_ENDPOINTS})
    print((work/"prepare_status.json").read_text(),end="")

def read_plan(args):
    work = Path(args.work).resolve()
    plan = json.loads(pinned(work/"plan.json",args.plan_sha256))
    require(all(plan[k] == v for k,v in plan_binding(work).items()),"Plan/control binding differs")
    accepted = intake_adapter.read_intake(work,plan["intake_receipt_sha256"])
    target = json.loads(pinned(work/"evidence/target_manifest.json",MANIFEST_SHA))
    registry = json.loads(pinned(work/"evidence/registry.json",REGISTRY_SHA))
    pinned(work/"evidence/source_interface_review.json",SOURCE_REVIEW_SHA)
    pinned(work/"evidence/intake_independent_review.json",INTAKE_REVIEW_SHA)
    pinned(work/"evidence/source_tree_binding.json",SOURCE_TREE_BINDING_SHA)
    rows = target_rows(target,registry,accepted)
    require(plan["accepted"] == accepted and plan["new_targets"] == rows,"Target plan differs")
    require(plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and sha(plan["tools"]["lean"]) == LEAN_SHA
            and sha(plan["tools"]["checker"]) == CHECKER_SHA,"Proof tools changed")
    builder = load_python(work/"trusted_build.py",BUILD_SHA,"p196_exact_original_builder")
    builder.ROOT = work/"lean"
    builder.LEAN = Path(plan["tools"]["lean"])
    builder.CHECKER = Path(plan["tools"]["checker"])
    builder.ENV = dict(os.environ,LEAN_PATH=str(builder.ROOT),
        LEAN_SYSROOT=str(builder.LEAN.parent.parent),LEAN_NUM_THREADS="1")
    return work,plan,builder

def gate_targets(args):
    work,plan,builder = read_plan(args)
    directory = work/"new_target_gate"
    directory.mkdir(exist_ok=False)
    receipt = {"schema":"p196-new-cohort-independent-target-gate/v1","status":"INCOMPLETE",
               "plan_sha256":args.plan_sha256,"started_utc":timestamp(),
               "intake_receipt_sha256":plan["intake_receipt_sha256"],
               "prior_gate_receipt_sha256":PRIOR_GATE_SHA,
               "accepted_dependency_compilations_in_this_gate":0,"accepted_dependency_replays":0,
               "requested_new_modules":[r["module"] for r in plan["new_targets"]],
               "requested_endpoint_audits":NEW_ENDPOINTS,"targets":[],"p196_decided":False}
    atomic_json(directory/"receipt.json",receipt)
    objects = {r["module"]:r["object_sha256"] for r in plan["accepted"]}
    try:
        check_sources(builder.ROOT,plan)
        check_objects(builder.ROOT,objects)
        for row in plan["new_targets"]:
            name = row["module"]
            target = builder.ROOT/(name.replace(".","/")+".olean")
            require(not target.exists(),"New target already has an object; no silent restart")
            record = {"module":name,"source_sha256":row["source_sha256"],
                      "endpoints":row["endpoints"],"status":"INCOMPLETE"}
            receipt["targets"].append(record)
            missing = [d for d in row["imports"] if d.startswith("P196.") and d not in objects]
            if missing:
                record.update({"status":"BLOCKED_MISSING_ACCEPTED_IMPORTS","missing_imports":missing})
                atomic_json(directory/"receipt.json",receipt)
                print(json.dumps({"module":name,"status":record["status"],
                                  "missing_imports":missing}),flush=True)
                continue
            atomic_json(directory/"receipt.json",receipt)
            try:
                builder.build(name)
                built = retain_builder_record(builder,row,record)
                require(built is not None and built["passed"] is True
                        and built["source_unchanged"] is True
                        and built["olean_sha256"] == sha(target)
                        and set(built["axioms"]) == set(row["endpoints"]),
                        "Strict build/replay or registered compile audit differs")
                require([s["name"] for s in built["steps"]] == ["compile","official_kernel_replay"]
                        and all(s["exit_code"] == 0 for s in built["steps"]),
                        "Build/replay steps are incomplete")
                object_sha = sha(target)
                audit_source = directory/(name.replace(".","_")+"_audit.lean")
                audit_source.write_text("import "+name+"\n"+
                    "".join("#print axioms "+endpoint+"\n" for endpoint in row["endpoints"]),
                    encoding="utf-8")
                audit_log = audit_source.with_suffix(".log")
                audit_step = run_process(builder,[str(builder.LEAN),"-j1",str(audit_source)],audit_log)
                observed = parse_axioms(audit_log.read_text(encoding="utf-8"))
                record.update({"object_sha256":object_sha,"imported_endpoint_audit":audit_step,
                               "imported_endpoint_axioms":observed})
                atomic_json(directory/"receipt.json",receipt)
                require(audit_step["exit_code"] == 0 and set(observed) == set(row["endpoints"])
                        and all(set(values) <= ALLOWED_AXIOMS for values in observed.values()),
                        "Imported endpoint axiom audit failed")
                require(sha(target) == object_sha,"New object changed during imported audit")
                check_sources(builder.ROOT,plan)
                check_objects(builder.ROOT,objects)
                target.chmod(0o444)
                objects[name] = object_sha
                record["status"] = "PASSED"
            except (Exception,SystemExit) as exc:
                record.update({"status":"FAILED_NOT_ACCEPTED","error_class":type(exc).__name__,
                               "error":str(exc)[:500]})
                retain_builder_record(builder,row,record)
                quarantine_target(target,directory,name,record)
                require(name not in objects,"Failed object entered the accepted dependency set")
                check_sources(builder.ROOT,plan)
                check_objects(builder.ROOT,objects)
            atomic_json(directory/"receipt.json",receipt)
            print(json.dumps({"module":name,"status":record["status"],
                              "builder_receipt_sha256":record.get("builder_receipt_sha256"),
                              "object_sha256":record.get("object_sha256")}),flush=True)
        check_sources(builder.ROOT,plan)
        check_objects(builder.ROOT,objects)
        passed = [r for r in receipt["targets"] if r["status"] == "PASSED"]
        failed = [r["module"] for r in receipt["targets"] if r["status"] == "FAILED_NOT_ACCEPTED"]
        blocked = [r["module"] for r in receipt["targets"] if r["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS"]
        audits = sum(len(r["imported_endpoint_axioms"]) for r in passed)
        complete = len(receipt["targets"]) == len(passed) == NEW_MODULES and audits == NEW_ENDPOINTS
        receipt.update({"status":"PASSED" if complete else "FAILED_INDIVIDUAL_RESULTS_PRESERVED",
                        "accepted_object_pairs_unchanged":ACCEPTED_COUNT,"new_objects_checked":len(passed),
                        "endpoint_audits_checked":audits,"failed_modules":failed,
                        "blocked_modules":blocked,"finished_utc":timestamp()})
        atomic_json(directory/"receipt.json",receipt)
        print(json.dumps({"status":receipt["status"],"new_targets_passed":len(passed),
                          "endpoint_audits":audits,"failed":failed,"blocked":blocked,
                          "receipt_sha256":sha(directory/"receipt.json")}),flush=True)
    except BaseException as exc:
        receipt.update({"status":"ABORTED_NOT_WHOLE_GATE_ACCEPTED",
                        "error_class":type(exc).__name__,"error":str(exc)[:500]})
        atomic_json(directory/"receipt.json",receipt)
        raise
    if receipt["status"] != "PASSED":
        raise SystemExit(1)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode",required=True)
    p = sub.add_parser("prepare")
    for key in ["prior-artifact","target-package","work","lean","checker"]:
        p.add_argument("--"+key,required=True)
    p = sub.add_parser("targets")
    p.add_argument("--work",required=True)
    p.add_argument("--plan-sha256",required=True)
    args = parser.parse_args()
    if args.mode == "prepare":
        prepare(args)
    else:
        gate_targets(args)

if __name__ == "__main__":
    main()

