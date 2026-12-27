#!/usr/bin/env python3
"""Inert Certified dependency template; Seeded FULL is bound and exact Mixed FULL remains required."""
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path("/workspace/scratch/41adaf5a294f")
MODULE = "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeCertifiedSeededLearnerTrace"
SOURCE_PIN = {"bytes": 3436, "sha256": "670673981e59e550abf91dc66adef3615d65c59f8e16393c76adc39da9bf4e85", "git_blob": "0b327ee90e13d254f20f2f0f7edbc97ce402d97a"}
SOURCE_COMMIT = "46c69797e68395ac2c3c6765f852cecc68dc8933"
SOURCE_API = {"path": "compile_source/independent_source_API_review.json", "bytes": 8304, "sha256": "c3e298ed194bf4cbe8d9b82b67cd255e1152f15dbeeb475c9768e585257435fc", "git_blob": "2b724b48462c6deec1027eda3a62fb1148c663a5"}
ROOT_API = {"path": "reference/current_source_Root_API_review.json", "bytes": 2137, "sha256": "9ca73c0e589db756730783d50cc3b2e1f4baa3c4403a266bfb0e8917d0629d9f", "git_blob": "703d6aafda1c54a9744100c578be8b54d55c8bf7"}
SOURCE_API_COMMIT = "81b6578f7082ddde8aa34c08fbabfc9deb0bf6c7"
ROOT_API_COMMIT = "ef66502c57cc3a00a7c2e6f428e1b83edd3e13fd"
SOURCE_REQUEST_COMMIT = "52c8b6a5341cc2403d3295f2537f00d762a1aaa5"
DONOR_MODULE = "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleFactsCertificate"
DONOR_COMMIT = "0e8d3a687bce91dd4ad7d8cfe7f193ce9d09e2af"
DONOR = {"plan": {"path": "reference/accepted_sample_facts_operations/plan.json", "bytes": 11915, "sha256": "6d07058f75af3c8959bf0fe2a38fe765688b73c408550d802600abbe1460657f", "git_blob": "6c9abb04a61d49eef16c162d5ff26899ad088ed8"}, "inventory": {"path": "reference/accepted_sample_facts_operations/compile_source/harness/import_inventory.json", "bytes": 45290, "sha256": "9f034aa197de67c698784f1ab6e3416834ae16010486ff4049694fc9a1921f8f", "git_blob": "163d643f29a737a6334e8aa64b8394a4e1a14b15"}, "requirements": {"path": "reference/accepted_sample_facts_operations/requirements.json", "bytes": 112116, "sha256": "b08ac12d7467465d66f0fc758e4f9f49aa7ecf1cd025251bcecdedb237bd4bae", "git_blob": "fbbc8485a1a87b4c4774fe9e007b40ce2c3a00ad"}, "checkout_index": {"path": "reference/accepted_sample_facts_operations/checkout_payload_index.json", "bytes": 17475, "sha256": "da0a65e071c1f9b58d4198fce23c7d0f3ef631ba9c08cb005a4919ff94adfad9", "git_blob": "ea9b48f91d1bb95031eac3b698477a200497c99f"}, "source_manifest": {"path": "reference/accepted_sample_facts_operations/source_manifest.json", "bytes": 270477, "sha256": "4346cc6c976d891dbbe0423d4dc8d58edebfeaa272712848bfe6996c0179500d", "git_blob": "a328ffa5487ab69c68df2832d213abe1cae79099"}}
FULLS = [{"path": "reference/native_finite_trace_label_full_acceptance.json", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement", "commit": "7428c845d29b218dd0e92d6d3a0eb1524c2106f7", "bytes": 5319, "sha256": "f05224e87c97cd355beac44fc223b2335ee3fe50b2590421fc1ab34381b9520b", "git_blob": "cc7e1748b173108da9aa0599cb364a24792d7cfe", "genuine_full": True, "plan_sha_field": "native_finite_trace_label_full_acceptance_sha256", "module_identity": {"source_sha256": "3f00a13643f15de9d3d6496f5e0a00dfb44e00889091c408caaed7a09a4a77a1", "source_bytes": 6464, "source_git_blob": "e443bc047e240ea85968af52e98e242f538fa534", "object_sha256": "da2b13183da2e1f4ffcfaad462058cf398b7eebc350d8c44cb236511bab7704c", "object_bytes": 260968, "object_git_blob": "9412222dd0fcc1d266a0af8a2c9e954224e4a8f1"}, "direct_p196_imports": ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement"], "required_fields": [{"field": ["schema"], "value": "p196.root.native_finite_trace_label_agreement.original_full_acceptance.v1"}, {"field": ["status"], "value": "PASS_NATIVE_FINITE_TRACE_LABEL_AGREEMENT_ORIGINAL_FULL_ACCEPTANCE"}, {"field": ["module"], "value": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement"}, {"field": ["source_sha256"], "value": "3f00a13643f15de9d3d6496f5e0a00dfb44e00889091c408caaed7a09a4a77a1"}, {"field": ["source_git_blob"], "value": "e443bc047e240ea85968af52e98e242f538fa534"}, {"field": ["source_bytes"], "value": 6464}, {"field": ["object_sha256"], "value": "da2b13183da2e1f4ffcfaad462058cf398b7eebc350d8c44cb236511bab7704c"}, {"field": ["object_git_blob"], "value": "9412222dd0fcc1d266a0af8a2c9e954224e4a8f1"}, {"field": ["object_bytes"], "value": 260968}, {"field": ["endpoints"], "value": ["Agent104.DFASafety.NativeCNF.NativeFiniteTraceLabelAgreement.checked_trace_label_agreement", "Agent104.DFASafety.NativeCNF.NativeFiniteTraceLabelAgreement.checked_labeled_cache_trace"]}, {"field": ["full_kernel_acceptance"], "value": True}, {"field": ["source_recompiles"], "value": 0}, {"field": ["old_import_compiles"], "value": 0}, {"field": ["old_proof_replays"], "value": 0}, {"field": ["original_intake_closed"], "value": True}, {"field": ["P196"], "value": "UNRESOLVED"}]}, {"path": "reference/native_seed_constructor_full_acceptance.json", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor", "commit": "cc512e03429ff8115ff923e3128152013d2e9ecf", "bytes": 14274, "sha256": "afabc12937fba06b604fe694cce3f66993f1bbbb87b884b48d777632a9627eb6", "git_blob": "dd20be9ac45f024518ed58d8c89af9233b09c797", "genuine_full": True, "plan_sha_field": "native_seed_constructor_full_acceptance_sha256", "module_identity": {"source_sha256": "557f1c62e12dbb2dc7413dd61cdc141b9b6fcc34d63812436bb2447731b1a2e2", "source_bytes": 14445, "source_git_blob": "7f9e8b50320641bf1f4cadf00118507d545cd6d2", "object_sha256": "b60dd4eed29c794064a5e8d1e9a32a08c3db8dfff4cd80b81c4ee570a704b994", "object_bytes": 1417416, "object_git_blob": "a9034887897fe938b2386e3df9c2d5b4db6b887d"}, "direct_p196_imports": ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules"], "required_fields": [{"field": ["schema"], "value": "p196-root-seed196-constructor-original-full-adoption-v1"}, {"field": ["status"], "value": "FULL_KERNEL_ACCEPTED_INITIAL_SEED196_CONSTRUCTOR"}, {"field": ["FULL"], "value": True}, {"field": ["full_kernel_acceptance"], "value": True}, {"field": ["independent_full_accepted"], "value": True}, {"field": ["module"], "value": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor"}, {"field": ["source_git_blob"], "value": "7f9e8b50320641bf1f4cadf00118507d545cd6d2"}, {"field": ["source_sha256"], "value": "557f1c62e12dbb2dc7413dd61cdc141b9b6fcc34d63812436bb2447731b1a2e2"}, {"field": ["source_bytes"], "value": 14445}, {"field": ["object_git_blob"], "value": "a9034887897fe938b2386e3df9c2d5b4db6b887d"}, {"field": ["object_sha256"], "value": "b60dd4eed29c794064a5e8d1e9a32a08c3db8dfff4cd80b81c4ee570a704b994"}, {"field": ["object_bytes"], "value": 1417416}, {"field": ["endpoints"], "value": ["Agent104.DFASafety.NativeCNF.Seed196Constructor.constructor196_facts_sound", "Agent104.DFASafety.NativeCNF.Seed196Constructor.constructor196_rules_checked", "Agent104.DFASafety.NativeCNF.Seed196Constructor.constructor196_relabel", "Agent104.DFASafety.NativeCNF.Seed196Constructor.constructor196_same_assignment"]}, {"field": ["original_intake_closed"], "value": True}, {"field": ["source_recompiles"], "value": 0}, {"field": ["old_proof_replays"], "value": 0}, {"field": ["P196"], "value": "UNRESOLVED"}]}, {"path": "reference/native_sample_facts_full_acceptance.json", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleFactsCertificate", "commit": "3d871ac4c70858f1e02e46f863c01141cf73bec6", "bytes": 10833, "sha256": "98b7be7e08bbdee10e3dde772556ceeddfcf67c0cadda669fdef58413d3b8b27", "git_blob": "def244abe820cc0253af9adf8cf12876b0c28625", "genuine_full": True, "plan_sha_field": "native_sample_facts_full_acceptance_sha256", "module_identity": {"source_sha256": "10747b7597474b4a09742b631e9dd053f68a0bb37b7579a6625ab17b0ce38bc1", "source_bytes": 6779, "source_git_blob": "6ebd9d20664b07676b37ec98519c71a7a693d04d", "object_sha256": "6395abda8e515c2e9d008320d99f660fca96bf6bc4df34f1851afc27bea0e587", "object_bytes": 152360, "object_git_blob": "8e3a88d69aafc2d27a4058f3365beff758aea4a3"}, "direct_p196_imports": ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation"], "required_fields": [{"field": ["schema"], "value": "p196.root.native_sample_facts_certificate.actual_FULL_acceptance.v1"}, {"field": ["status"], "value": "FULL_ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_KERNEL_FRESH_TWO_ENDPOINT_AXIOMS"}, {"field": ["acceptance_status"], "value": "ACCEPTED_ORIGINAL"}, {"field": ["module"], "value": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleFactsCertificate"}, {"field": ["source_sha256"], "value": "10747b7597474b4a09742b631e9dd053f68a0bb37b7579a6625ab17b0ce38bc1"}, {"field": ["source_bytes"], "value": 6779}, {"field": ["source"], "value": {"commit": "3f7f3d9510f6aff7924ca999ab9d5855449264bb", "path": "compile_source/NativeSampleFactsCertificate.lean.txt", "mode": "100644", "bytes": 6779, "sha256": "10747b7597474b4a09742b631e9dd053f68a0bb37b7579a6625ab17b0ce38bc1", "git_blob": "6ebd9d20664b07676b37ec98519c71a7a693d04d"}}, {"field": ["object"], "value": {"bytes": 152360, "sha256": "6395abda8e515c2e9d008320d99f660fca96bf6bc4df34f1851afc27bea0e587", "git_blob": "8e3a88d69aafc2d27a4058f3365beff758aea4a3"}}, {"field": ["endpoints"], "value": ["Agent104.DFASafety.NativeCNF.NativeSampleFactsCertificate.checked_sample_facts_sound", "Agent104.DFASafety.NativeCNF.NativeSampleFactsCertificate.checked_certified_sample_trace"]}, {"field": ["full_kernel_acceptance"], "value": True}, {"field": ["root_full_acceptance"], "value": True}, {"field": ["new_target_compilations"], "value": 1}, {"field": ["official_replays"], "value": 1}, {"field": ["fresh_imported_axiom_audits"], "value": 1}, {"field": ["accepted_import_compiles"], "value": 0}, {"field": ["accepted_import_replays"], "value": 0}, {"field": ["original_and_decoder_permanently_closed"], "value": True}, {"field": ["P196"], "value": "UNRESOLVED"}]}, {"path": "reference/native_seeded_edge_full_acceptance.json", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace", "commit": "5e9e680d1509313ca8da90dea3963ee8654d49ac", "bytes": 16426, "sha256": "d4f2a7a7e9b35ec33b059e3c4f5e5d0afef4237a8e0418cb2e5624adea29894a", "git_blob": "27d1249561d35be6f8b4b7c245ca4fb4b10c64bc", "genuine_full": True, "plan_sha_field": "native_seeded_edge_full_acceptance_sha256", "module_identity": {"source_sha256": "4e7a91651b11f4008e256d093d040be9e092c713dd35b72b9374730b1e055b00", "source_bytes": 7569, "source_git_blob": "5b818c6b70f97ffb1bbf26fd9fc9b0ce93537049", "object_sha256": "07c9f33682c3ad37f3e99d913677f1f8c5866161f9d95e19b3a6c69e15fe2d26", "object_bytes": 132912, "object_git_blob": "b5e739155d9f77e4d0353ac473d5f9007f773880"}, "direct_p196_imports": ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement"], "required_fields": [{"field": ["schema"], "value": "p196.root.native_seeded_edge_trace.actual_FULL_acceptance.v1"}, {"field": ["status"], "value": "FULL_ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_KERNEL_FRESH_TWO_ENDPOINT_AXIOMS"}, {"field": ["acceptance_status"], "value": "FULL"}, {"field": ["module"], "value": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace"}, {"field": ["module_count"], "value": 1}, {"field": ["endpoint_count"], "value": 2}, {"field": ["source_sha256"], "value": "4e7a91651b11f4008e256d093d040be9e092c713dd35b72b9374730b1e055b00"}, {"field": ["source_bytes"], "value": 7569}, {"field": ["object_sha256"], "value": "07c9f33682c3ad37f3e99d913677f1f8c5866161f9d95e19b3a6c69e15fe2d26"}, {"field": ["object_bytes"], "value": 132912}, {"field": ["full_kernel_acceptance"], "value": True}, {"field": ["root_full_acceptance"], "value": True}, {"field": ["accepted_dependencies"], "value": 40}, {"field": ["required_dependencies"], "value": 40}, {"field": ["complete_target_closure"], "value": 41}, {"field": ["accepted_imports_unchanged"], "value": True}, {"field": ["protected_inputs_unchanged"], "value": True}, {"field": ["new_target_compilations"], "value": 0}, {"field": ["historical_target_compilations"], "value": 1}, {"field": ["official_replays"], "value": 1}, {"field": ["fresh_imported_axiom_audits"], "value": 1}, {"field": ["fresh_endpoint_audits"], "value": 2}, {"field": ["accepted_import_compiles"], "value": 0}, {"field": ["accepted_import_replays"], "value": 0}, {"field": ["source_recompile"], "value": False}, {"field": ["original_log_requests"], "value": 1}, {"field": ["decoder_invocations"], "value": 1}, {"field": ["archive_requests"], "value": 0}, {"field": ["original_and_decoder_permanently_closed"], "value": True}, {"field": ["prior_CNF_satisfaction_removed"], "value": True}, {"field": ["same_M_rc_x_pool_label_and_assignment"], "value": True}, {"field": ["actual_capture_authenticity_proved"], "value": False}, {"field": ["allocator_authenticity_proved"], "value": False}, {"field": ["whole_native_CNF_equivalence_claimed"], "value": False}, {"field": ["invariant_or_DFA_existence_claimed"], "value": False}, {"field": ["native_enablement"], "value": False}, {"field": ["P196"], "value": "UNRESOLVED"}, {"field": ["source"], "value": {"commit": "af257013317a063b5baa009f350709bf979754bd", "bytes": 7569, "sha256": "4e7a91651b11f4008e256d093d040be9e092c713dd35b72b9374730b1e055b00", "git_blob": "5b818c6b70f97ffb1bbf26fd9fc9b0ce93537049"}}, {"field": ["object"], "value": {"bytes": 132912, "sha256": "07c9f33682c3ad37f3e99d913677f1f8c5866161f9d95e19b3a6c69e15fe2d26", "git_blob": "b5e739155d9f77e4d0353ac473d5f9007f773880"}}, {"field": ["endpoints"], "value": ["Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_constructor_labels", "Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_seeded_edge_trace"]}, {"field": ["compile_actual"], "value": {"source_commit": "f730928bbec6205e6a793250647e95a30679e5ce", "source_tree": "80e5bc269b7d7730247cabb2ac4980fc65725543", "operations_parent": "ad9c178009c56681e859d20f72f28a5e5c5141dc", "run_id": 52051090231, "job_id": 160942058639, "run_attempt": 1, "branch": "research/41ada-native-seeded-edge-trace-closed-namespace-repair1-compile", "workflow_path": ".github/workflows/research-41ada-native-seeded-edge-trace-closed-namespace-repair1-compile.yml", "event": "push", "conclusion": "failure"}}, {"field": ["official_actual"], "value": {"source_commit": "59e6a94e200724b188e2f55d4c11af7a74e4b98e", "source_tree": "cd6b9983e4b3ff366f90520b8dcf9e489c24b990", "operations_parent": "0b7b907e2969fc99a9f8f7af9c064c0f4cea2ed1", "run_id": 52058856385, "job_id": 160966941238, "run_attempt": 1, "branch": "research/41ada-native-seeded-edge-trace-closed-namespace-repair1-same-object-official1", "workflow_path": ".github/workflows/research-41ada-native-seeded-edge-trace-closed-namespace-repair1-same-object-official1.yml", "event": "push", "conclusion": "success"}}, {"field": ["compile", "status"], "value": "COMPILER_SUCCESS"}, {"field": ["compile", "returncode"], "value": 0}, {"field": ["compile", "receipt_sha256"], "value": "72121ddcd5a0af1b359513c9a8c6efa18e4e177e1ce5f5381a86e43f72577fe1"}, {"field": ["compile", "Root_strict_acceptance"], "value": "fe79b607ffeba614b4ea3510d8bcc680b81c6197"}, {"field": ["official_kernel", "status"], "value": "PASS"}, {"field": ["official_kernel", "returncode"], "value": 0}, {"field": ["official_kernel", "same_object"], "value": True}, {"field": ["official_kernel", "source_recompile"], "value": False}, {"field": ["imported_axiom_audit", "status"], "value": "PASS"}, {"field": ["imported_axiom_audit", "returncode"], "value": 0}, {"field": ["imported_axiom_audit", "query_invocations"], "value": 1}, {"field": ["ordered_axioms"], "value": [{"endpoint": "Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_constructor_labels", "axioms": ["propext", "Quot.sound"]}, {"endpoint": "Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_seeded_edge_trace", "axioms": ["propext", "Classical.choice", "Quot.sound"]}]}, {"field": ["original_compile_intake"], "value": {"original_requests": 1, "decoder_invocations": 1, "archive_requests": 0, "permanently_closed": True}}, {"field": ["independent_review", "commit"], "value": "21cf4af1a61e8b3be6aa128aa15b7a180677ed38"}], "status": "ACCEPTED_GENUINE_ROOT_FULL_COMPILE_AND_DISTINCT_OFFICIAL", "full_record_scope": "Compile and official tuples are separate and exact; workflow failure of the strict run is retained."}, {"path": "reference/native_mixed_seeded_full_acceptance.json", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededLearnerTrace", "commit": None, "bytes": None, "sha256": None, "git_blob": None, "genuine_full": False, "plan_sha_field": "native_mixed_seeded_full_acceptance_sha256", "module_identity": {"source_sha256": "2f2511d28f6e14bbe87290d25724862836f2c860aed197c408cbe10a30425c2a", "source_bytes": 9239, "source_git_blob": "84ea831030b7478fa6ab8b059a8e51b7a74d5f97", "object_sha256": None, "object_bytes": None, "object_git_blob": None}, "direct_p196_imports": ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation"], "required_fields": None, "status": "PENDING_GENUINE_ROOT_FULL_NO_EXECUTION"}]
DIRECT = ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededLearnerTrace", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleFactsCertificate"]
EXTRA = ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleFactsCertificate", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededLearnerTrace"]
ENDPOINTS = ["Agent104.DFASafety.NativeCNF.NativeCertifiedSeededLearnerTrace.checked_certified_seeded_learner_trace"]
SOURCE_API_FIELDS = [{"field": ["schema"], "value": "p196-independent-native-certified-seeded-learner-trace-source-API-review-v1"}, {"field": ["status"], "value": "PASS_NATIVE_CERTIFIED_SEEDED_LEARNER_TRACE_SOURCE_API"}, {"field": ["reviewed_commit"], "value": "52c8b6a5341cc2403d3295f2537f00d762a1aaa5"}, {"field": ["source_commit"], "value": "46c69797e68395ac2c3c6765f852cecc68dc8933"}, {"field": ["module"], "value": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeCertifiedSeededLearnerTrace"}, {"field": ["source_bytes"], "value": 3436}, {"field": ["source_sha256"], "value": "670673981e59e550abf91dc66adef3615d65c59f8e16393c76adc39da9bf4e85"}, {"field": ["source_git_blob"], "value": "0b327ee90e13d254f20f2f0f7edbc97ce402d97a"}, {"field": ["endpoints"], "value": ["Agent104.DFASafety.NativeCNF.NativeCertifiedSeededLearnerTrace.checked_certified_seeded_learner_trace"]}, {"field": ["endpoint_count"], "value": 1}, {"field": ["source_only"], "value": True}, {"field": ["target_compiled"], "value": False}, {"field": ["full_kernel_acceptance"], "value": False}, {"field": ["execution_authorized"], "value": False}, {"field": ["same_assignment"], "value": True}, {"field": ["fully_qualified_Closed_retained"], "value": True}, {"field": ["fully_qualified_Safe_retained"], "value": True}, {"field": ["original_folded_seed_acceptance_retained"], "value": True}, {"field": ["current_accepted_FULL_imports"], "value": 42}, {"field": ["current_pending_FULL_imports"], "value": 2}, {"field": ["prospective_imports"], "value": 44}, {"field": ["prospective_total_closure"], "value": 45}, {"field": ["P196"], "value": "UNRESOLVED"}]
ROOT_API_FIELDS = [{"field": ["schema"], "value": "p196.root.native_certified_seeded_learner_trace.source_API_adoption.v1"}, {"field": ["status"], "value": "PASS_NATIVE_CERTIFIED_SEEDED_LEARNER_TRACE_SOURCE_API_ROOT_ADOPTION"}, {"field": ["source_commit"], "value": "46c69797e68395ac2c3c6765f852cecc68dc8933"}, {"field": ["module"], "value": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeCertifiedSeededLearnerTrace"}, {"field": ["source"], "value": {"bytes": 3436, "sha256": "670673981e59e550abf91dc66adef3615d65c59f8e16393c76adc39da9bf4e85", "git_blob": "0b327ee90e13d254f20f2f0f7edbc97ce402d97a"}}, {"field": ["endpoint"], "value": "Agent104.DFASafety.NativeCNF.NativeCertifiedSeededLearnerTrace.checked_certified_seeded_learner_trace"}, {"field": ["endpoint_count"], "value": 1}, {"field": ["independent_peer"], "value": "81b6578f7082ddde8aa34c08fbabfc9deb0bf6c7"}, {"field": ["independent_review"], "value": {"bytes": 8304, "sha256": "c3e298ed194bf4cbe8d9b82b67cd255e1152f15dbeeb475c9768e585257435fc", "git_blob": "2b724b48462c6deec1027eda3a62fb1148c663a5"}}, {"field": ["source_only"], "value": True}, {"field": ["compiler_calls"], "value": 0}, {"field": ["actual_object"], "value": None}, {"field": ["full_kernel_acceptance"], "value": False}, {"field": ["FactsSound_derived"], "value": True}, {"field": ["initial_CNF_SAT_derived"], "value": True}, {"field": ["fully_qualified_Closed_Safe_original_seed_retained"], "value": True}, {"field": ["same_supplied_DFA_pool_label_assignment"], "value": True}, {"field": ["prospective_imports"], "value": 44}, {"field": ["prospective_closure"], "value": 45}, {"field": ["current_genuine_FULL"], "value": 42}, {"field": ["current_pending_FULL_modules"], "value": ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededLearnerTrace"]}, {"field": ["execution_authorized"], "value": False}, {"field": ["P196"], "value": "UNRESOLVED"}]
COUNTS = {'imports': 44, 'closure': 45, 'protected_paths': int('__CST_PROTECTED_COUNT__'), 'distinct_payloads': int('__CST_PAYLOAD_COUNT__'), 'new_destinations': int('__CST_NEW_DESTINATION_COUNT__'), 'checkout_payloads': int('__CST_CHECKOUT_COUNT__'), 'checkout_bytes': int('__CST_CHECKOUT_TOTAL_BYTES__'), 'checkout_maximum': int('__CST_CHECKOUT_MAXIMUM_BYTES__'), 'compile_protections': int('__CST_COMPILE_PROTECTION_COUNT__'), 'official_protections': int('__CST_OFFICIAL_PROTECTION_COUNT__')}

def need(value, message):
    if not value:
        raise RuntimeError(message)

def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def relative(name):
    path = Path(name)
    need(type(name) is str and path.parts and not path.is_absolute() and
         '..' not in path.parts and '\\' not in name and path.as_posix() == name,
         'Canonical owned source evidence path')
    return path

def read(package, name, pin, size=None):
    path = package / relative(name)
    need(path.is_file() and not path.is_symlink(), 'Regular source evidence')
    need(size is None or path.stat().st_size == size, 'Exact evidence size')
    need(sha(path) == pin, 'Exact source evidence digest')
    return json.loads(path.read_bytes())

def pinned(package, descriptor):
    return read(package, descriptor['path'], descriptor['sha256'], descriptor['bytes'])

def field(record, names):
    for name in names:
        need(type(record) is dict and name in record, 'Required accepted record field')
        record = record[name]
    return record

def require_dependencies(package, plan):
    raise RuntimeError('INERT Certified preparation: genuine pending FULL records, final data pins and independent operations acceptance required')
    need(plan['module'] == MODULE and plan['source_sha256'] == SOURCE_PIN['sha256'] and
         plan['source_bytes'] == SOURCE_PIN['bytes'] and plan['source_git_blob'] == SOURCE_PIN['git_blob'] and
         plan['accepted_dependencies'] == plan['required_dependencies'] == COUNTS['imports'] and
         plan['target_closure'] == COUNTS['closure'] and plan['pending_full_dependencies'] == 0 and
         plan['source_api_review_pending'] is False and plan['direct_full_acceptance_pending'] is False,
         'All 44 genuine accepted imports required before provider or runtime context')
    donor_plan = pinned(package, DONOR['plan'])
    old_inventory = pinned(package, DONOR['inventory'])
    old_requirements = pinned(package, DONOR['requirements'])
    old_index = pinned(package, DONOR['checkout_index'])
    pinned(package, DONOR['source_manifest'])
    need(donor_plan['module'] == DONOR_MODULE and donor_plan['accepted_dependencies'] == 39 and
         donor_plan['required_dependencies'] == 39 and donor_plan['target_closure'] == 40 and
         donor_plan['protected_paths'] == 126 and donor_plan['distinct_payloads'] == 122 and
         donor_plan['checkout_payload_count'] == 92 and plan['donor_operations']['commit'] == DONOR_COMMIT,
         'Exact accepted SampleFacts metadata; no historical validator invocation')
    need(len(FULLS) == len({d['module'] for d in FULLS}) == 5,
         'Five exact additions beyond the 39 accepted donor rows')
    for descriptor in FULLS:
        need(descriptor['genuine_full'] is True and
             type(descriptor['commit']) is str and re.fullmatch('[0-9a-f]{40}', descriptor['commit']) is not None and
             type(descriptor['sha256']) is str and re.fullmatch('[0-9a-f]{64}', descriptor['sha256']) is not None and
             type(descriptor['required_fields']) is list and descriptor['required_fields'],
             'No pending or reconstructed FULL descriptor may reach restoration')
        full = pinned(package, descriptor)
        need(full['module'] == descriptor['module'] and full['full_kernel_acceptance'] is True,
             'Exact genuine accepted FULL module')
        for expectation in descriptor['required_fields']:
            observed = field(full, expectation['field'])
            need(type(observed) is type(expectation['value']) and observed == expectation['value'],
                 'Actual immutable FULL selector without an invented schema field')
        need(plan[descriptor['plan_sha_field']] == descriptor['sha256'],
             'Every new FULL record is a current plan and dispatch input')
    api = pinned(package, SOURCE_API)
    root_api = pinned(package, ROOT_API)
    for record, expectations in [(api, SOURCE_API_FIELDS), (root_api, ROOT_API_FIELDS)]:
        for expectation in expectations:
            observed = field(record, expectation['field'])
            need(type(observed) is type(expectation['value']) and observed == expectation['value'],
                 'Exact independent source/API and Root-adoption selectors')
    need(api['reviewed_commit'] == SOURCE_REQUEST_COMMIT and api['source_commit'] == SOURCE_COMMIT and
         api['endpoints'] == ENDPOINTS == plan['endpoints'] and root_api['source_commit'] == SOURCE_COMMIT and
         root_api['independent_peer'] == SOURCE_API_COMMIT and
         plan['source_api_review_commit'] == SOURCE_API_COMMIT and
         plan['source_api_review_sha256'] == SOURCE_API['sha256'] and
         plan['source_Root_API_review_sha256'] == ROOT_API['sha256'] and
         plan['source_API_Root_review']['commit'] == ROOT_API_COMMIT,
         'Distinct genuine source peer and Root adoption; historical 42+2 freeze counts stay historical')
    inventory = read(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    need(inventory['module'] == MODULE and inventory['direct_p196_imports'] == DIRECT and
         inventory['direct_standard_imports'] == [] and
         inventory['accepted_dependency_modules'] == inventory['required_dependency_modules'] == COUNTS['imports'] and
         inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == COUNTS['closure'],
         'Exact current 44-import inventory')
    by_name = {row['module']:row for row in inventory['modules']}
    old_by_name = {row['module']:row for row in old_inventory['modules']}
    need(len(by_name) == len(inventory['modules']) == 44 and len(old_by_name) == 39 and
         set(by_name) == set(old_by_name) | set(EXTRA) and set(EXTRA).isdisjoint(old_by_name) and
         all(by_name.get(name) == row for name,row in old_by_name.items()),
         'All 39 accepted donor rows retained exactly; only the five current imported additions are added')
    for descriptor in FULLS:
        own = by_name[descriptor['module']]
        for key in ['source_sha256','source_bytes','source_git_blob','object_sha256','object_bytes','object_git_blob']:
            need(own[key] == descriptor['module_identity'][key], 'Imported pair bound to genuine current FULL')
        need(own['direct_p196_imports'] == descriptor['direct_p196_imports'] and
             own['full_acceptance_commit'] == descriptor['commit'] and own['full_kernel_acceptance'] is True,
             'Exact direct import dependency headers and actual FULL provenance')
    need(all(name in by_name for row in by_name.values() for name in row['direct_p196_imports']),
         'Complete imported dependency graph')
    pins = {name:{'source':row['source_sha256'],'object':row['object_sha256']} for name,row in by_name.items()}
    expected_imports = []
    for name,row in by_name.items():
        for kind,extension in [('source','.lean'),('object','.olean')]:
            path = 'anchored_successor_normalization/native/lean/' + name.replace('.','/') + extension
            need(row[kind] == path, 'Canonical physical import path')
            expected_imports.append({'path':str(ROOT/path),'sha256':row[kind+'_sha256'],'bytes':row[kind+'_bytes']})
    expected_imports.sort(key=lambda row:row['path'])
    accepted = read(package, 'accepted_imports.json', plan['accepted_import_receipt_sha256'])
    need(accepted['schema'] == 'p196-native-certified-seeded-learner-trace-accepted-imports-v1' and
         accepted['status'] == 'FROZEN_44_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS' and
         accepted['accepted_dependency_modules'] == accepted['required_dependency_modules'] == 44 and
         accepted['pending_full_dependency_modules'] == 0 and accepted['target_closure_modules'] == 45 and
         len(expected_imports) == 88 and accepted['protected_files'] == expected_imports,
         'Exactly 88 accepted source/object paths')
    requirements = read(package, 'requirements.json', plan['requirements_sha256'])
    additions = read(package, 'restoration_additions.json', plan['restoration_additions_sha256'])
    need(requirements['schema'] == 'p196-native-certified-seeded-learner-trace-restoration-requirements-v1' and
         requirements['status'] == 'BOUND_EXACT_ACCEPTED_IMPORTS' and
         requirements['accepted_dependencies'] == requirements['required_dependencies'] == 44 and
         requirements['pending_full_dependencies'] == 0 and requirements['target_closure'] == 45 and
         requirements['source_api_review_pending'] is False and requirements['direct_full_acceptance_pending'] is False and
         requirements['artifacts'] == old_requirements['artifacts'] and requirements['runtime'] == old_requirements['runtime'],
         'Unchanged accepted runtime and artifact identities')
    old_paths = {row['path']:row for row in old_requirements['destinations']}
    paths = {row['path']:row for row in requirements['destinations']}
    need(len(old_paths) == 126 and len(old_requirements['contents']) == 122 and
         len(paths) == len(requirements['destinations']) == COUNTS['protected_paths'] and
         all(paths.get(path) == row for path,row in old_paths.items()) and
         all(requirements['contents'].get(key) == value for key,value in old_requirements['contents'].items()),
         'All 126 prior destinations and 122 payload locators unchanged')
    new_rows = {entry['destination']:entry['row'] for entry in additions['additions']}
    need(len(new_rows) == len(additions['additions']) == COUNTS['new_destinations'] and
         set(new_rows).isdisjoint(old_paths) and paths == dict(old_paths, **new_rows) and
         requirements['required_paths'] == COUNTS['protected_paths'] and
         len(requirements['contents']) == requirements['distinct_payloads'] == COUNTS['distinct_payloads'],
         'Only the exact explicit current additions')
    for entry in additions['additions']:
        row = entry['row']
        need(row['path'] == entry['destination'] and row['content_key'] == row['sha256'] and
             requirements['contents'][row['content_key']] == entry['content'],
             'Each new destination has its exact frozen immutable payload locator')
    inputs = read(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    expected_files = [{'path':row['path'],'sha256':row['sha256'],'bytes':row['bytes']}
                      for row in sorted(paths.values(),key=lambda row:row['path'])]
    need(inputs['schema'] == 'p196-native-certified-seeded-learner-trace-execution-inputs-v1' and
         inputs['status'] == 'FROZEN_FULL_IMPORTS_AND_SAME_LABEL_SOURCE' and
         inputs['module'] == MODULE and inputs['source_sha256'] == SOURCE_PIN['sha256'] and
         inputs['source_bytes'] == SOURCE_PIN['bytes'] and inputs['dependency_count'] == 44 and
         inputs['complete_closure_count'] == 45 and inputs['protected_files'] == expected_files and
         plan['protected_paths'] == len(expected_files) == COUNTS['protected_paths'],
         'Current complete strict-compilation protection map')
    for row in expected_imports:
        need(row['path'] in paths and {key:paths[row['path']][key] for key in ['path','sha256','bytes']} == row,
             'Every current imported source/object pair is protected')
    index = read(package, 'checkout_payload_index.json', plan['checkout_payload_index_sha256'])
    entries = {row['sha256']:row for row in index['entries']}
    needed = {}
    for content in requirements['contents'].values():
        candidate = content if content['kind'] == 'git_blob' else content.get('carrier')
        if candidate is not None:
            need(candidate['kind'] == 'git_blob' and candidate['repository'] == 'taco-jpg/p196-algorithm',
                 'Existing repository immutable checkout only')
            value = {'bytes':candidate['bytes'],'git_blob':candidate['blob'],'sha256':candidate['sha256']}
            need(value['sha256'] not in needed or needed[value['sha256']] == value, 'Consistent immutable alias')
            needed[value['sha256']] = value
    need(entries == needed and len(entries) == len(index['entries']) == plan['checkout_payload_count'] == COUNTS['checkout_payloads'] and
         len(old_index['entries']) == 92 and all(entries.get(row['sha256']) == row for row in old_index['entries']) and
         index['git_tree'] == plan['checkout_payload_tree'] and index['origin_requirements']['sha256'] == plan['requirements_sha256'] and
         sum(row['bytes'] for row in entries.values()) == plan['checkout_payload_bytes'] == COUNTS['checkout_bytes'] and
         max(row['bytes'] for row in entries.values()) == plan['checkout_maximum_payload_bytes'] == COUNTS['checkout_maximum'],
         'All 92 inherited checkout payloads plus exact current additions and derived byte totals')
    return {'schema':'p196-native-certified-seeded-learner-trace-actual-dependency-readback-v1',
            'status':'PASS_EXACT_ACCEPTED_SEEDED_MIXED_SAMPLE_FACTS_CERTIFIED_IMPORT_BINDING',
            'accepted_dependency_modules':44,'complete_target_closure':45,
            'protected_paths':COUNTS['protected_paths'],'distinct_payloads':COUNTS['distinct_payloads'],
            'accepted_module_pins':pins,'source_api_review_sha256':SOURCE_API['sha256'],
            'source_Root_API_review_sha256':ROOT_API['sha256'],
            'native_cache_trace_full_acceptance_sha256':plan['native_cache_trace_full_acceptance_sha256'],
            'native_finite_label_full_acceptance_sha256':plan['native_finite_label_full_acceptance_sha256'],
            'native_sample_unit_full_acceptance_sha256':plan['native_sample_unit_full_acceptance_sha256'],
            'old_import_compiles':0,'old_proof_replays':0,'old_validator_invocations':0,
            'compiler_calls':0,'checker_calls':0,'restoration_calls':0,'native_enablement':False}
