#!/usr/bin/env python3
"""Bind genuine Constructor and FiniteTrace FULL records; preserve all accepted donor inputs."""
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path("/workspace/scratch/41adaf5a294f")
MODULE = "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace"
SOURCE_PIN = {"bytes": 7569, "sha256": "4e7a91651b11f4008e256d093d040be9e092c713dd35b72b9374730b1e055b00", "git_blob": "5b818c6b70f97ffb1bbf26fd9fc9b0ce93537049"}
SOURCE_COMMIT = "af257013317a063b5baa009f350709bf979754bd"
SOURCE_API = {"path": "compile_source/independent_source_API_review.json", "bytes": 4283, "sha256": "0fbc5fef41a8723c25f323d2d4a17281ca6174ff27144bf0f84bf2d8c577c17e", "git_blob": "81559cf51a51f731b0001ce831a1b78761cc0d70"}
SOURCE_API_COMMIT = "62de6f0614e025b2a562e2fe779597cd821bd7da"
SOURCE_API_GATE = "PASS_NATIVE_SEEDED_EDGE_TRACE_CLOSED_NAMESPACE_REPAIR1_SOURCE_API"
CURRENT_SOURCE_API_REQUIRED_FIELDS = {"status": "PASS_NATIVE_SEEDED_EDGE_TRACE_CLOSED_NAMESPACE_REPAIR1_SOURCE_API", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace", "source_sha256": "4e7a91651b11f4008e256d093d040be9e092c713dd35b72b9374730b1e055b00", "source_git_blob": "5b818c6b70f97ffb1bbf26fd9fc9b0ce93537049", "source_bytes": 7569, "exact_source_edits": 1, "qualified_Closed_predicate": "Agent104.DFASafety.FinitePrefixCertificate.Closed", "same_original_M": True, "proof_bodies_unchanged": True, "definitions_unchanged": True, "imports_unchanged": True, "endpoint_count": 2, "endpoints": ["Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_constructor_labels", "Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_seeded_edge_trace"], "accepted_imports": 40, "total_closure": 41, "no_added_public_hypothesis": True, "intended_Closed_premise_made_explicit": True, "target_compiled": False, "compiler_calls": 0, "old_proof_replays": 0, "full_kernel_acceptance": False, "P196": "UNRESOLVED"}
CURRENT_SOURCE_API_ADDITIONAL_FIELDS = {"reviewed_commit": "af257013317a063b5baa009f350709bf979754bd", "reviewed_tree": "eca6ec602c3f73807cb921bf70bb4addd1d7b1d7", "current_new_checks": 44, "current_failures": 0, "all_checks_pass": True, "source_only": True, "execution_authorized": False, "actual_object": None, "original_intake_calls": 0, "decoder_invocations": 0, "fixture_calls": 0}
CURRENT_ROOT_API_REQUIRED_FIELDS = {"schema": "p196.root.native_seeded_edge_trace.closed_namespace_repair1.source_API_adoption.v1", "status": "PASS_ROOT_NATIVE_SEEDED_EDGE_TRACE_CLOSED_NAMESPACE_REPAIR1_SOURCE_API", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace", "source_commit": "af257013317a063b5baa009f350709bf979754bd", "source": {"bytes": 7569, "sha256": "4e7a91651b11f4008e256d093d040be9e092c713dd35b72b9374730b1e055b00", "git_blob": "5b818c6b70f97ffb1bbf26fd9fc9b0ce93537049"}, "endpoints": ["Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_constructor_labels", "Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_seeded_edge_trace"], "endpoint_count": 2, "accepted_imports": 40, "total_closure": 41, "qualified_Closed_predicate": "Agent104.DFASafety.FinitePrefixCertificate.Closed", "proof_bodies_unchanged": True, "definitions_unchanged": True, "imports_unchanged": True, "intended_Closed_premise_made_explicit": True, "prior_elaborated_type_equivalence_claimed": False, "independent_review": {"commit": "62de6f0614e025b2a562e2fe779597cd821bd7da", "bytes": 4283, "sha256": "0fbc5fef41a8723c25f323d2d4a17281ca6174ff27144bf0f84bf2d8c577c17e", "git_blob": "81559cf51a51f731b0001ce831a1b78761cc0d70", "new_checks": 44, "required_fields": 22, "exact_paths": 21}, "Root_consumer_passes": 26, "original_failure_Root_adoption": "823a4e5e3cabc9f9c943e433195009460dcfa021", "source_only": True, "execution_authorized": False, "source_compiler_calls": 0, "compiler_calls": 0, "original_intake_calls": 0, "decoder_invocations": 0, "old_validator_replays": 0, "actual_object": None, "actual_compile_receipt": None, "full_kernel_acceptance": False, "native_enablement": False, "P196": "UNRESOLVED"}
HISTORICAL_UNION_SOURCE_COMMIT = "c34bed072b7ef066408dfd9c076ca58bceb837ec"
ROOT_API = {"path": "reference/current_Root_source_API_adoption.json", "bytes": 1837, "sha256": "dcb56de978d8a8f04eb53fb724f8fc31d1abf489a5cf404a116db0de7cd5f0ae", "git_blob": "edddb303e92bef51ae61472868803bb5ca050e2e"}
ROOT_API_COMMIT = "5d9d82ba279e6383a2ddee0d1555c50d194c53b7"
UNION = {"path": "reference/dependency_union.json", "bytes": 65682, "sha256": "3c8fce6b850d8d55353c285d6076c3b33d84d2970d818d320fa9bfb0dfef23a2", "git_blob": "11dcf0b8653271491636e587757fd2c86dc352b9"}
DONOR = {"plan": {"path": "reference/accepted_finite_trace_metadata/plan.json", "mode": "100644", "bytes": 10606, "sha256": "069f9a35042c26a7f5cfc53895373325429a679ad1a1df65e0b29a40378fea3b", "git_blob": "43cb925ff2315c3f2437e6fbb9c6c636dd6acc80"}, "inventory": {"path": "reference/accepted_finite_trace_metadata/inventory.json", "mode": "100644", "bytes": 43326, "sha256": "e38dd28f3bd2a9a72f1c0c233410c362ae70772172e52d30e27c28901dea062a", "git_blob": "4020a821f201e35fbb9ac96095791ada1e75375b"}, "requirements": {"path": "reference/accepted_finite_trace_metadata/requirements.json", "mode": "100644", "bytes": 99744, "sha256": "18cffea86647403ac97ed3594cd51f148a7bc406962579bae23b83a9738eec09", "git_blob": "a1cd5e988e9aa580a92c2eefa0a9cf5e3fa3b805"}, "checkout_index": {"path": "reference/accepted_finite_trace_metadata/checkout_index.json", "mode": "100644", "bytes": 14902, "sha256": "8feb5a10230643920a8dd32fa163b271014e85ffd5aefbe9f5fc8861095fb976", "git_blob": "fec0717c63c35f3f76316544f6439d7d782240a2"}, "source_manifest": {"path": "reference/accepted_finite_trace_metadata/source_manifest.json", "mode": "100644", "bytes": 160926, "sha256": "a0cc992716918748dae9213ded7bb3f0cec6b8789b234519490f6b8ac14b0d52", "git_blob": "babf4a35c342e1376f323c287227b09a9dfd663c"}}
DONOR_COMMIT = "fd67cd7b0e969c796da191bd3095a8bd0e65d865"
DIRECT = ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement"]
ENDPOINTS = ["Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_constructor_labels", "Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_seeded_edge_trace"]
FULLS = [{"path": "reference/constructor_full_acceptance.json", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor", "commit": "cc512e03429ff8115ff923e3128152013d2e9ecf", "bytes": 14274, "sha256": "afabc12937fba06b604fe694cce3f66993f1bbbb87b884b48d777632a9627eb6", "git_blob": "dd20be9ac45f024518ed58d8c89af9233b09c797", "genuine_full": True, "plan_sha_field": "constructor_full_acceptance_sha256", "module_identity": {"source_sha256": "557f1c62e12dbb2dc7413dd61cdc141b9b6fcc34d63812436bb2447731b1a2e2", "source_bytes": 14445, "source_git_blob": "7f9e8b50320641bf1f4cadf00118507d545cd6d2", "object_sha256": "b60dd4eed29c794064a5e8d1e9a32a08c3db8dfff4cd80b81c4ee570a704b994", "object_bytes": 1417416, "object_git_blob": "a9034887897fe938b2386e3df9c2d5b4db6b887d"}, "direct_p196_imports": ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules"], "required_fields": [{"field": ["schema"], "value": "p196-root-seed196-constructor-original-full-adoption-v1"}, {"field": ["status"], "value": "FULL_KERNEL_ACCEPTED_INITIAL_SEED196_CONSTRUCTOR"}, {"field": ["FULL"], "value": True}, {"field": ["full_kernel_acceptance"], "value": True}, {"field": ["independent_full_accepted"], "value": True}, {"field": ["module"], "value": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor"}, {"field": ["endpoints"], "value": ["Agent104.DFASafety.NativeCNF.Seed196Constructor.constructor196_facts_sound", "Agent104.DFASafety.NativeCNF.Seed196Constructor.constructor196_rules_checked", "Agent104.DFASafety.NativeCNF.Seed196Constructor.constructor196_relabel", "Agent104.DFASafety.NativeCNF.Seed196Constructor.constructor196_same_assignment"]}, {"field": ["peer_commit"], "value": "2e60e779f0ea61cfc77d336a195bfea7f8a3c11b"}, {"field": ["peer_git_blob"], "value": "a47297f5417c8418ee4ba08387727682f99da3dc"}, {"field": ["peer_sha256"], "value": "c25067c71cb4cda03ccd3c48186e6deff6074b1799bf05dfcbe6695bf88c0723"}, {"field": ["all_checks_pass"], "value": True}, {"field": ["source_commit"], "value": "2351b1339e22cf19df7e11a14a06552db68531da"}, {"field": ["mathematical_source_commit"], "value": "66fc3717f4f4f0847128df47f89630570b1f01f9"}, {"field": ["source_git_blob"], "value": "7f9e8b50320641bf1f4cadf00118507d545cd6d2"}, {"field": ["source_sha256"], "value": "557f1c62e12dbb2dc7413dd61cdc141b9b6fcc34d63812436bb2447731b1a2e2"}, {"field": ["source_bytes"], "value": 14445}, {"field": ["object_git_blob"], "value": "a9034887897fe938b2386e3df9c2d5b4db6b887d"}, {"field": ["object_sha256"], "value": "b60dd4eed29c794064a5e8d1e9a32a08c3db8dfff4cd80b81c4ee570a704b994"}, {"field": ["object_bytes"], "value": 1417416}, {"field": ["compile_receipt_sha256"], "value": "f222bf8a450a572b77d5115c9c5ab1077a0eab23f882a32af873f045952182ca"}, {"field": ["official_receipt_sha256"], "value": "6c86c8cf3c19f900d7843297e11d2ccc8994c444c8942e6a561e44bbaf8b3856"}, {"field": ["run_id"], "value": 51910247650}, {"field": ["job_id"], "value": 160493630714}, {"field": ["attempt"], "value": 1}, {"field": ["accepted_imports"], "value": 30}, {"field": ["closure"], "value": 31}, {"field": ["raw_protections"], "value": 412}, {"field": ["normalized_protections"], "value": 352}, {"field": ["all72original_protections_preserved"], "value": True}, {"field": ["axioms"], "value": {"Agent104.DFASafety.NativeCNF.Seed196Constructor.constructor196_facts_sound": ["propext"], "Agent104.DFASafety.NativeCNF.Seed196Constructor.constructor196_rules_checked": ["propext", "Quot.sound"], "Agent104.DFASafety.NativeCNF.Seed196Constructor.constructor196_relabel": ["propext", "Quot.sound"], "Agent104.DFASafety.NativeCNF.Seed196Constructor.constructor196_same_assignment": ["propext", "Classical.choice", "Quot.sound"]}}, {"field": ["physical_acceptance_center"], "value": 9}, {"field": ["physical_terminal_slot"], "value": 10}, {"field": ["original_log_requests"], "value": 1}, {"field": ["decoder_invocations"], "value": 1}, {"field": ["original_artifact_reads"], "value": 0}, {"field": ["original_intake_closed"], "value": True}, {"field": ["source_recompiles"], "value": 0}, {"field": ["old_proof_replays"], "value": 0}, {"field": ["invariant_existence_asserted"], "value": False}, {"field": ["whole_native_cnf_equivalence_claimed"], "value": False}, {"field": ["scope"], "value": "The four endpoints establish the seven ordered initial seed196/transition constructor blocks with the same supplied DFA, rc/x interpretation, pool, label, and resulting truth assignment. The native physical acceptance key uses [7] with center some 9, the physical e key uses slot 10, and the existing Lean sample word uses some 18. PoolLabelAgreement and the seed-acceptance premise remain explicit. The fragment ends at its first positive seed unit; it is not the entire current builder or a P196 solution."}, {"field": ["P196"], "value": "UNRESOLVED"}], "historical_import_resources_preserved_exactly": True, "current_new_target_limits_remain": {"timeout_per_stage": 60, "address_space_limit_bytes": 8589934592, "lean_threads": 1, "stack_kib": 262144, "warning_as_error": True}}, {"path": "reference/finite_trace_full_acceptance.json", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement", "commit": "7428c845d29b218dd0e92d6d3a0eb1524c2106f7", "bytes": 5319, "sha256": "f05224e87c97cd355beac44fc223b2335ee3fe50b2590421fc1ab34381b9520b", "git_blob": "cc7e1748b173108da9aa0599cb364a24792d7cfe", "genuine_full": True, "plan_sha_field": "finite_trace_full_acceptance_sha256", "module_identity": {"source_sha256": "3f00a13643f15de9d3d6496f5e0a00dfb44e00889091c408caaed7a09a4a77a1", "source_bytes": 6464, "source_git_blob": "e443bc047e240ea85968af52e98e242f538fa534", "object_sha256": "da2b13183da2e1f4ffcfaad462058cf398b7eebc350d8c44cb236511bab7704c", "object_bytes": 260968, "object_git_blob": "9412222dd0fcc1d266a0af8a2c9e954224e4a8f1"}, "direct_p196_imports": ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement"], "required_fields": [{"field": ["schema"], "value": "p196.root.native_finite_trace_label_agreement.original_full_acceptance.v1"}, {"field": ["status"], "value": "PASS_NATIVE_FINITE_TRACE_LABEL_AGREEMENT_ORIGINAL_FULL_ACCEPTANCE"}, {"field": ["module"], "value": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement"}, {"field": ["source_commit"], "value": "4169173e7618da2b65eb5255b0f8a5509e845506"}, {"field": ["run_id"], "value": 52036605984}, {"field": ["job_id"], "value": 160895425827}, {"field": ["attempt"], "value": 1}, {"field": ["source_sha256"], "value": "3f00a13643f15de9d3d6496f5e0a00dfb44e00889091c408caaed7a09a4a77a1"}, {"field": ["source_git_blob"], "value": "e443bc047e240ea85968af52e98e242f538fa534"}, {"field": ["source_bytes"], "value": 6464}, {"field": ["object_sha256"], "value": "da2b13183da2e1f4ffcfaad462058cf398b7eebc350d8c44cb236511bab7704c"}, {"field": ["object_git_blob"], "value": "9412222dd0fcc1d266a0af8a2c9e954224e4a8f1"}, {"field": ["object_bytes"], "value": 260968}, {"field": ["accepted_imports"], "value": 38}, {"field": ["total_closure"], "value": 39}, {"field": ["endpoint_count"], "value": 2}, {"field": ["endpoints"], "value": ["Agent104.DFASafety.NativeCNF.NativeFiniteTraceLabelAgreement.checked_trace_label_agreement", "Agent104.DFASafety.NativeCNF.NativeFiniteTraceLabelAgreement.checked_labeled_cache_trace"]}, {"field": ["ordered_axioms"], "value": {"Agent104.DFASafety.NativeCNF.NativeFiniteTraceLabelAgreement.checked_trace_label_agreement": ["propext", "Quot.sound"], "Agent104.DFASafety.NativeCNF.NativeFiniteTraceLabelAgreement.checked_labeled_cache_trace": ["propext", "Classical.choice", "Quot.sound"]}}, {"field": ["target_source_compiler_calls"], "value": 1}, {"field": ["official_replays"], "value": 1}, {"field": ["fresh_imported_axiom_audits"], "value": 1}, {"field": ["fresh_endpoint_audits"], "value": 2}, {"field": ["source_recompiles"], "value": 0}, {"field": ["old_import_compiles"], "value": 0}, {"field": ["old_proof_replays"], "value": 0}, {"field": ["original_log_requests"], "value": 1}, {"field": ["decoder_invocations"], "value": 1}, {"field": ["original_artifact_reads"], "value": 0}, {"field": ["original_intake_closed"], "value": True}, {"field": ["all_protected_inputs_unchanged"], "value": True}, {"field": ["compile_protections"], "value": 112}, {"field": ["official_protections"], "value": 134}, {"field": ["full_kernel_acceptance"], "value": True}, {"field": ["native_enablement"], "value": False}, {"field": ["whole_native_CNF_equivalence"], "value": False}, {"field": ["P196"], "value": "UNRESOLVED"}, {"field": ["source_preparation_commit"], "value": "889c3003bc3da224aec6933136e1485c6e22f0f5"}, {"field": ["source_API_commit"], "value": "cf5dfdfe5e9e3bc33b91c1c438d3573250739558"}, {"field": ["source_file"], "value": "NativeFiniteTraceLabelAgreement.lean"}, {"field": ["object_file"], "value": "NativeFiniteTraceLabelAgreement.olean"}, {"field": ["actual_ordered_endpoint_count"], "value": 2}, {"field": ["compile_receipt_sha256"], "value": "dbebb32eaf14649f3983a9137351c0e2359a9ce589482ccf8ebf85718d153428"}, {"field": ["official_receipt_sha256"], "value": "6945e6d911bb16cb85c21928a9cc2515763412fa1e43bb52bb31a2bd8a62d6c5"}, {"field": ["separate_kernel_receipt_sha256"], "value": "e140aa614fcb7ac78749fc6ae8f8967c504f898d2339d7aa46182eb41e6b8037"}, {"field": ["separate_axiom_receipt_sha256"], "value": "c9bed5d11b3af5a809f51309cda99673cb884f94a5639a2605aa96cc8a51f68a"}, {"field": ["official_report_sha256"], "value": "da0e7c177dd9179ba0610d235d0dabdcdb28c9f45ac1ebcbb6627e689b8a2da0"}, {"field": ["compile_wall_seconds"], "value": 0.4682902779999978}, {"field": ["compile_max_rss_kib"], "value": 518904}, {"field": ["kernel_seconds"], "value": 0.21639494800000136}, {"field": ["fresh_audit_seconds"], "value": 0.2163465209999913}, {"field": ["resources"], "value": {"compile_timeout_seconds": 60, "official_timeout_per_step": 60, "address_space_limit_bytes": 8589934592, "lean_threads": 1, "stack_kib": 262144, "warning_as_error": True}}, {"field": ["original_custody_commit"], "value": "826c3962050a5be6c5cc0e6c67fde43a2126569f"}, {"field": ["original_custody_tree"], "value": "17f82133e2ac42dc81f7f8632ba3785b3f397f49"}, {"field": ["original_custody_prefix"], "value": "reproduction/actual196_native_finite_trace_label_agreement_41ada/original_first_compile_52036605984/complete_custody"}, {"field": ["original_custody_paths"], "value": 38}, {"field": ["original_raw_pin"], "value": {"bytes": 1139173, "sha256": "ef23cb73af95cbe6892be16184b0cdf92e6d6f449eaf53c33996d337626ba6f3", "git_blob": "20faf771a4118fc7df092b565707d3666879392e"}}, {"field": ["decoded_result"], "value": {"bytes": 1625781, "sha256": "5f6d54c11445b1e825203df72e699b26ccbde1f04f284fb77a9e9de944830f7c", "git_blob": "14c312edb99513c72984fa50080ede9ac0f00000"}}, {"field": ["prior_protections"], "value": 111}, {"field": ["independent_review_commit"], "value": "f31fca7e1d642fa23a9205065eb235dc6bf53db7"}, {"field": ["independent_review_pin"], "value": {"bytes": 10704, "sha256": "006140635552861821689a3c538adcc05b30a741cf8786b7cda389af7d74321b", "git_blob": "0bc8561a2a9f35cdd74ff32541b6ad587d8b6464"}}, {"field": ["independent_publication_paths"], "value": 84}, {"field": ["independent_current_passes"], "value": 572}, {"field": ["independent_current_failures"], "value": 0}, {"field": ["Root_actual_evidence_commit"], "value": "93af4e29eec460c16bd91a3e61222654f6eacd61"}, {"field": ["Root_actual_evidence_checks"], "value": 53}, {"field": ["Root_consumer_checks"], "value": 38}, {"field": ["Root_checks_all_pass"], "value": True}, {"field": ["prior_checks_adopted_without_replay"], "value": True}, {"field": ["root_new_compiler_calls"], "value": 0}, {"field": ["root_new_kernel_calls"], "value": 0}, {"field": ["root_new_decoder_calls"], "value": 0}, {"field": ["header_selector_failure_preserved_and_resolved"], "value": True}, {"field": ["reviewer_binary_hash_input_type_failure_preserved_and_resolved"], "value": True}, {"field": ["runtime_catalogue_failure_preserved"], "value": True}, {"field": ["runtime_status"], "value": "READY_PINNED_TOOLS_ONLY"}, {"field": ["actual_native_capture_claimed"], "value": False}, {"field": ["scope"], "value": "For any finite trace, the checked certificates derive every request's label agreement, including duplicates and cache hits. With the same supplied closed DFA, pool, label, captured requests and initial assignment, checked trace capture preserves cache coherence, the ordered CNF delta, admissibility, and satisfaction by that exact assignment. Initial CNF satisfaction and authentic capture/allocation remain premises. No complete native encoder equivalence or P196 conclusion is asserted."}], "historical_import_resources_preserved_exactly": True, "current_new_target_limits_remain": {"timeout_per_stage": 60, "address_space_limit_bytes": 8589934592, "lean_threads": 1, "stack_kib": 262144, "warning_as_error": True}}]
COUNTS = {"imports": 40, "closure": 41, "protected_paths": 123, "distinct_payloads": 120, "new_destinations": 12, "compile_protections": 124, "official_protections": 146, "checkout_payloads": 90, "checkout_bytes": 11221145, "checkout_maximum": 3154488}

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
    need(plan['module'] == MODULE and plan['source_sha256'] == SOURCE_PIN['sha256'] and
         plan['source_bytes'] == SOURCE_PIN['bytes'] and plan['source_git_blob'] == SOURCE_PIN['git_blob'] and
         plan['accepted_dependencies'] == plan['required_dependencies'] == COUNTS['imports'] and
         plan['target_closure'] == COUNTS['closure'] and plan['pending_full_dependencies'] == 0 and
         plan['source_api_review_pending'] is False and plan['direct_full_acceptance_pending'] is False,
         'All 40 current imports and both genuine direct FULL records required')
    donor_plan = pinned(package, DONOR['plan'])
    old_inventory = pinned(package, DONOR['inventory'])
    old_requirements = pinned(package, DONOR['requirements'])
    old_index = pinned(package, DONOR['checkout_index'])
    pinned(package, DONOR['source_manifest'])
    need(donor_plan['module'] == DIRECT[1] and donor_plan['accepted_dependencies'] == 38 and
         donor_plan['required_dependencies'] == 38 and donor_plan['target_closure'] == 39 and
         donor_plan['protected_paths'] == 111 and donor_plan['distinct_payloads'] == 109 and
         donor_plan['checkout_payload_count'] == 79 and
         plan['donor_operations']['commit'] == DONOR_COMMIT,
         'Exact accepted FiniteTrace operations metadata; no historical validator invocation')
    direct = []
    for descriptor in FULLS:
        full = pinned(package, descriptor)
        need(full['module'] == descriptor['module'], 'Exact accepted FULL module')
        for expectation in descriptor['required_fields']:
            observed = field(full, expectation['field'])
            need(type(observed) is type(expectation['value']) and observed == expectation['value'],
                 'Exact independently adopted genuine FULL field')
        need(descriptor['genuine_full'] is True and full['full_kernel_acceptance'] is True and
             plan[descriptor['plan_sha_field']] == descriptor['sha256'],
             'Both exact genuine direct FULL records are current plan and dispatch inputs')
        direct.append(descriptor['module'])
    need(direct == DIRECT, 'Exact two direct imports in source order')
    api = pinned(package, SOURCE_API)
    for key, expected in dict(CURRENT_SOURCE_API_REQUIRED_FIELDS, **CURRENT_SOURCE_API_ADDITIONAL_FIELDS).items():
        observed = api.get(key)
        need(type(observed) is type(expected) and observed == expected,
             'Exact current narrow source/API peer field: ' + key)
    need(api['status'] == SOURCE_API_GATE and api['module'] == MODULE and
         api['source_sha256'] == SOURCE_PIN['sha256'] and api['source_bytes'] == SOURCE_PIN['bytes'] and
         api['source_git_blob'] == SOURCE_PIN['git_blob'] and api['reviewed_commit'] == SOURCE_COMMIT and
         api['endpoints'] == ENDPOINTS == plan['endpoints'] and
         plan['source_api_review_commit'] == SOURCE_API_COMMIT and
         plan['source_api_review_sha256'] == SOURCE_API['sha256'],
         'Current qualified-Closed repair source and exact narrow peer; old broad semantics remain historical')
    root_api = pinned(package, ROOT_API)
    for key, expected in CURRENT_ROOT_API_REQUIRED_FIELDS.items():
        observed = root_api.get(key)
        need(type(observed) is type(expected) and observed == expected,
             'Exact current Root namespace-repair source/API field: ' + key)
    need(root_api['source_commit'] == SOURCE_COMMIT and root_api['source'] == SOURCE_PIN and
         root_api['endpoints'] == ENDPOINTS and
         root_api['independent_review']['commit'] == SOURCE_API_COMMIT and
         all(root_api['independent_review'][key] == SOURCE_API[key] for key in ['bytes','sha256','git_blob']) and
         plan['source_Root_API_adoption_sha256'] == ROOT_API['sha256'] and
         plan['source_API_Root_adoption']['commit'] == ROOT_API_COMMIT,
         'Exact current Root narrow source/API adoption; activation remains independently gated')
    union = pinned(package, UNION)
    need(union['source_commit'] == HISTORICAL_UNION_SOURCE_COMMIT and
         plan['historical_dependency_union_source_commit'] == HISTORICAL_UNION_SOURCE_COMMIT and union['target_module'] == MODULE and
         union['direct_imports'] == DIRECT and union['all_checks_pass'] is True and
         union['counts']['prospective_imports'] == 40 and union['counts']['prospective_target_closure'] == 41 and
         union['counts']['already_accepted_pairs'] == 39 and union['counts']['pending_dependency_pairs'] == 1 and
         union['pending_dependency']['module'] == DIRECT[1] and
         plan['dependency_union_sha256'] == UNION['sha256'],
         'Exact historical union; its one pending import is supplied by the genuine current FULL above')
    inventory = read(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    need(inventory['module'] == MODULE and inventory['direct_p196_imports'] == DIRECT and
         inventory['direct_standard_imports'] == [] and
         inventory['accepted_dependency_modules'] == inventory['required_dependency_modules'] == COUNTS['imports'] and
         inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == COUNTS['closure'],
         'Exact current 40-import inventory')
    by_name = {row['module']:row for row in inventory['modules']}
    old_by_name = {row['module']:row for row in old_inventory['modules']}
    need(len(by_name) == len(inventory['modules']) == 40 and len(old_by_name) == 38 and
         set(by_name) == set(old_by_name) | set(DIRECT) and
         all(by_name.get(name) == row for name,row in old_by_name.items()),
         'All 38 accepted donor rows retained exactly; only two imported targets appended')
    for descriptor in FULLS:
        own = by_name[descriptor['module']]
        for key in ['source_sha256','source_bytes','source_git_blob','object_sha256','object_bytes','object_git_blob']:
            need(own[key] == descriptor['module_identity'][key], 'Imported pair bound to genuine current FULL')
        need(own['direct_p196_imports'] == descriptor['direct_p196_imports'] and
             own['full_acceptance_commit'] == descriptor['commit'] and own['full_kernel_acceptance'] is True,
             'Exact new import dependency headers and actual FULL provenance')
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
    need(accepted['schema'] == 'p196-native-seeded-edge-trace-accepted-imports-v1' and
         accepted['status'] == 'FROZEN_40_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS' and
         accepted['accepted_dependency_modules'] == accepted['required_dependency_modules'] == 40 and
         accepted['pending_full_dependency_modules'] == 0 and accepted['target_closure_modules'] == 41 and
         len(expected_imports) == 80 and accepted['protected_files'] == expected_imports,
         'Exactly 80 accepted source/object paths')
    requirements = read(package, 'requirements.json', plan['requirements_sha256'])
    additions = read(package, 'restoration_additions.json', plan['restoration_additions_sha256'])
    need(requirements['schema'] == 'p196-native-seeded-edge-trace-restoration-requirements-v1' and
         requirements['status'] == 'BOUND_EXACT_ACCEPTED_IMPORTS' and
         requirements['accepted_dependencies'] == requirements['required_dependencies'] == 40 and
         requirements['pending_full_dependencies'] == 0 and requirements['target_closure'] == 41 and
         requirements['source_api_review_pending'] is False and requirements['direct_full_acceptance_pending'] is False and
         requirements['artifacts'] == old_requirements['artifacts'] and requirements['runtime'] == old_requirements['runtime'],
         'Unchanged accepted runtime and artifact identities')
    old_paths = {row['path']:row for row in old_requirements['destinations']}
    paths = {row['path']:row for row in requirements['destinations']}
    need(len(old_paths) == 111 and len(old_requirements['contents']) == 109 and
         len(paths) == len(requirements['destinations']) == COUNTS['protected_paths'] and
         all(paths.get(path) == row for path,row in old_paths.items()) and
         all(requirements['contents'].get(key) == value for key,value in old_requirements['contents'].items()),
         'All 111 prior destinations and 109 payload locators unchanged')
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
    need(inputs['schema'] == 'p196-native-seeded-edge-trace-execution-inputs-v1' and
         inputs['status'] == 'FROZEN_FULL_IMPORTS_AND_SAME_LABEL_SOURCE' and
         inputs['module'] == MODULE and inputs['source_sha256'] == SOURCE_PIN['sha256'] and
         inputs['source_bytes'] == SOURCE_PIN['bytes'] and inputs['dependency_count'] == 40 and
         inputs['complete_closure_count'] == 41 and inputs['protected_files'] == expected_files and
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
         len(old_index['entries']) == 79 and all(entries.get(row['sha256']) == row for row in old_index['entries']) and
         index['git_tree'] == plan['checkout_payload_tree'] and index['origin_requirements']['sha256'] == plan['requirements_sha256'] and
         sum(row['bytes'] for row in entries.values()) == plan['checkout_payload_bytes'] == COUNTS['checkout_bytes'] and
         max(row['bytes'] for row in entries.values()) == plan['checkout_maximum_payload_bytes'] == COUNTS['checkout_maximum'],
         'All 79 inherited checkout payloads plus exact current additions and derived byte totals')
    return {'schema':'p196-native-seeded-edge-trace-actual-dependency-readback-v1',
            'status':'PASS_EXACT_ACCEPTED_CONSTRUCTOR_AND_FINITE_TRACE_FULL_SEEDED_EDGE_IMPORT_BINDING',
            'accepted_dependency_modules':40,'complete_target_closure':41,
            'protected_paths':COUNTS['protected_paths'],'distinct_payloads':COUNTS['distinct_payloads'],
            'accepted_module_pins':pins,'source_api_review_sha256':SOURCE_API['sha256'],
            'source_Root_API_adoption_sha256':ROOT_API['sha256'],'dependency_union_sha256':UNION['sha256'],
            'constructor_full_acceptance_sha256':plan['constructor_full_acceptance_sha256'],
            'finite_trace_full_acceptance_sha256':plan['finite_trace_full_acceptance_sha256'],
            'old_import_compiles':0,'old_proof_replays':0,'old_validator_invocations':0,
            'compiler_calls':0,'checker_calls':0,'restoration_calls':0,'native_enablement':False}
