#!/usr/bin/env python3
"""Bind genuine Seeded and SampleUnit FULL records; preserve all accepted donor inputs."""
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path("/workspace/scratch/41adaf5a294f")
MODULE = "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededLearnerTrace"
SOURCE_PIN = {"bytes": 9239, "sha256": "2f2511d28f6e14bbe87290d25724862836f2c860aed197c408cbe10a30425c2a", "git_blob": "84ea831030b7478fa6ab8b059a8e51b7a74d5f97"}
SOURCE_COMMIT = "d95e540fbe1ad7ec8b56558426ca26cd783d39ee"
SOURCE_API = {"path": "compile_source/independent_source_API_review.json", "bytes": 6315, "sha256": "96f2be5191ff6c96791811843e159ff1524fc02fc126e4ef88fbdaedf69303da", "git_blob": "b50837615494d351ab1208b1159ab8cdabe814ca"}
SOURCE_API_COMMIT = "d815987675db8b0268b8abfed7f055f626d2ed7a"
SOURCE_API_GATE = "PASS_NATIVE_SEEDED_LEARNER_TRACE_CLOSED_NAMESPACE_SOURCE_API"
CURRENT_SOURCE_API_REQUIRED_FIELDS = {"status": "PASS_NATIVE_SEEDED_LEARNER_TRACE_CLOSED_NAMESPACE_SOURCE_API", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededLearnerTrace", "source_sha256": "2f2511d28f6e14bbe87290d25724862836f2c860aed197c408cbe10a30425c2a", "source_git_blob": "84ea831030b7478fa6ab8b059a8e51b7a74d5f97", "source_bytes": 9239, "exact_source_edits": 3, "qualified_Closed_predicate": "Agent104.DFASafety.FinitePrefixCertificate.Closed", "same_original_M": True, "proof_bodies_unchanged": True, "definitions_unchanged": True, "imports_unchanged": True, "endpoint_count": 3, "endpoints": ["Agent104.DFASafety.NativeCNF.NativeSeededLearnerTrace.checked_learner_call_preserves_same_assignment", "Agent104.DFASafety.NativeCNF.NativeSeededLearnerTrace.checked_learner_trace_preserves_same_assignment", "Agent104.DFASafety.NativeCNF.NativeSeededLearnerTrace.checked_seeded_learner_trace"], "genuine_FULL_imports": 40, "pending_FULL_imports": ["NativeSeededEdgeTrace", "NativeSampleUnitContinuation"], "prospective_imports": 42, "total_closure": 43, "no_added_public_hypothesis": True, "intended_Closed_premise_made_explicit": True, "target_compiled": False, "compiler_calls": 0, "old_proof_replays": 0, "full_kernel_acceptance": False, "P196": "UNRESOLVED"}
CURRENT_SOURCE_API_ADDITIONAL_FIELDS = {"reviewed_commit": "d95e540fbe1ad7ec8b56558426ca26cd783d39ee", "reviewed_tree": "e4866221f1fae6156fe17a4085da7e1e8f4b9e06", "current_passes": 44, "current_failures": 0, "all_checks_pass": True}
CURRENT_ROOT_API_REQUIRED_FIELDS = {"schema": "p196.root.native_seeded_learner_trace.closed_namespace_source_API_adoption.v1", "status": "PASS_CURRENT_NARROW_SOURCE_API_UNCOMPILED", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededLearnerTrace", "source_commit": "d95e540fbe1ad7ec8b56558426ca26cd783d39ee", "source_tree": "e4866221f1fae6156fe17a4085da7e1e8f4b9e06", "source": {"bytes": 9239, "sha256": "2f2511d28f6e14bbe87290d25724862836f2c860aed197c408cbe10a30425c2a", "git_blob": "84ea831030b7478fa6ab8b059a8e51b7a74d5f97"}, "independent_review_commit": "d815987675db8b0268b8abfed7f055f626d2ed7a", "independent_review": {"bytes": 6315, "sha256": "96f2be5191ff6c96791811843e159ff1524fc02fc126e4ef88fbdaedf69303da", "git_blob": "b50837615494d351ab1208b1159ab8cdabe814ca"}, "independent_new_passes": 44, "prior_222_passes_preserved_without_replay": True, "Root_current_consumer_passes": 31, "Root_exact_peer_paths": 37, "three_explicit_Closed_binder_edits": True, "proof_definitions_imports_unchanged": True, "same_original_M": True, "current_Seeded_source_API": {"source_commit": "af257013317a063b5baa009f350709bf979754bd", "source": {"bytes": 7569, "sha256": "4e7a91651b11f4008e256d093d040be9e092c713dd35b72b9374730b1e055b00", "git_blob": "5b818c6b70f97ffb1bbf26fd9fc9b0ce93537049"}, "peer": {"commit": "62de6f0614e025b2a562e2fe779597cd821bd7da", "bytes": 4283, "sha256": "0fbc5fef41a8723c25f323d2d4a17281ca6174ff27144bf0f84bf2d8c577c17e", "git_blob": "81559cf51a51f731b0001ce831a1b78761cc0d70"}, "Root": {"commit": "5d9d82ba279e6383a2ddee0d1555c50d194c53b7", "bytes": 1837, "sha256": "dcb56de978d8a8f04eb53fb724f8fc31d1abf489a5cf404a116db0de7cd5f0ae", "git_blob": "edddb303e92bef51ae61472868803bb5ca050e2e"}}, "prospective_imports": 42, "prospective_closure": 43, "source_freeze_FULL_imports": 40, "source_freeze_pending_FULL_imports": ["NativeSeededEdgeTrace", "NativeSampleUnitContinuation"], "live_dependency_state_separate": True, "compiler_calls": 0, "full_kernel_acceptance": False, "scope": "Same original M, rc, x, pool, label and assignment; Closed and semantic facts remain explicit. Actual capture authenticity remains external.", "P196": "UNRESOLVED"}
HISTORICAL_UNION_SOURCE_COMMIT = "d95e540fbe1ad7ec8b56558426ca26cd783d39ee"
ROOT_API = {"path": "reference/current_source_Root_API_adoption.json", "bytes": 2354, "sha256": "34f05fb2aa71b5c8049303ce7fa19134dddb76c6310b69e99f67e47af6826dd5", "git_blob": "8f32866357e66d097a0353a3f2d31d4428878413"}
ROOT_API_COMMIT = "c6d1e9ceabe2f936b3fc3ec24dda13f586fac8e8"
UNION = {"path": "metadata/mixed_seeded_prospective_import_inventory.json", "mode": "100644", "bytes": 48371, "sha256": "c9bcb420923bb0453179a798f4fa5c6402148765b3905bd8a45372cc59be0809", "git_blob": "5dea31cdfd40a90fadb9cc4706e89c3f350cebd7"}
DONOR = {"plan": {"path": "reference/frozen_seeded_repair1_operations_metadata/plan.json", "mode": "100644", "bytes": 14912, "sha256": "a56a164a12fbe25c7e9cc849eef78813bf1a36cbaf910292b8b03fa22a0c6cff", "git_blob": "3210493e9ac1f087f47d00f4ea46b6a29d29ab8f"}, "inventory": {"path": "reference/frozen_seeded_repair1_operations_metadata/inventory.json", "mode": "100644", "bytes": 46942, "sha256": "2e86fd1d6067bc539b93f7fc780f387a11492543158c2314d427f7ef25e8214a", "git_blob": "ba19a2343d91319fc74f74bee6833878dc90b55e"}, "requirements": {"path": "reference/frozen_seeded_repair1_operations_metadata/requirements.json", "mode": "100644", "bytes": 110802, "sha256": "90a847524b1105e2250e2f2130ed2053723619933321b08a734764cabd5ffac5", "git_blob": "f49ea1bcfd6bbfbf2327f2718b49a4bcbd567705"}, "checkout_index": {"path": "reference/frozen_seeded_repair1_operations_metadata/checkout_index.json", "mode": "100644", "bytes": 17225, "sha256": "97e4531dc913eb7c50b183bdf583d317d8f48b620a1b455ee402b36d151ea4ab", "git_blob": "68681856db8f58dc28e8f996ae6927d882f613fb"}, "source_manifest": {"path": "reference/frozen_seeded_repair1_operations_metadata/source_manifest.json", "mode": "100644", "bytes": 224323, "sha256": "f954daf4c7728fbdaa044a3822cf988a4057e774092e5d51238c3a427a23494a", "git_blob": "da2e104103b4a8bbfda269ac2ad2367cf7253ce9"}}
DONOR_COMMIT = "ad9c178009c56681e859d20f72f28a5e5c5141dc"
DIRECT = ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededEdgeTrace", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation"]
ENDPOINTS = ["Agent104.DFASafety.NativeCNF.NativeSeededLearnerTrace.checked_learner_call_preserves_same_assignment", "Agent104.DFASafety.NativeCNF.NativeSeededLearnerTrace.checked_learner_trace_preserves_same_assignment", "Agent104.DFASafety.NativeCNF.NativeSeededLearnerTrace.checked_seeded_learner_trace"]
FULLS = [__MIXED_SEEDED_FULL_DESCRIPTOR__, {"path": "reference/native_sample_unit_full_acceptance.json", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation", "commit": "2cb29d9c6ce712be39f4b7baa6e3c860f2a9fac9", "bytes": 10219, "sha256": "a9265f69c2c0caef1df1b3809934c84531d2fed5e30923fbff90e7c1856ba984", "git_blob": "8273e8746f737865b95c2e5594606ad94f1ce905", "genuine_full": True, "module_identity": {"source_sha256": "28cdd97d7fec270844e5ec35f6a8428a0b09a29aaf3a9930960a1fb2507b5e9b", "source_bytes": 14346, "source_git_blob": "e7590e2c680a2ab4751489be7b92301a935e55d6", "object_sha256": "1aff18eefa24ecb6f9af9412f97bb9d94ff74a92924f5059661bd1ee9de69a8d", "object_bytes": 491696, "object_git_blob": "11eedeb0119b73067d7b15710e0a66b8da91e8df"}, "direct_p196_imports": ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement"], "required_fields": [{"field": ["schema"], "value": "p196.root.native_sample_unit_continuation.actual_FULL_acceptance.v1"}, {"field": ["status"], "value": "FULL_ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_KERNEL_FRESH_THREE_ENDPOINT_AXIOMS"}, {"field": ["acceptance_status"], "value": "ACCEPTED_ORIGINAL"}, {"field": ["module"], "value": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation"}, {"field": ["module_count"], "value": 1}, {"field": ["endpoint_count"], "value": 3}, {"field": ["endpoints"], "value": ["Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_call_exact", "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_preserves_same_assignment", "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_trace_preserves_same_assignment"]}, {"field": ["source"], "value": {"bytes": 14346, "sha256": "28cdd97d7fec270844e5ec35f6a8428a0b09a29aaf3a9930960a1fb2507b5e9b", "git_blob": "e7590e2c680a2ab4751489be7b92301a935e55d6"}}, {"field": ["source_preparation_commit"], "value": "3ca2d2cdc471e069bdf6bbb81b9b468cc0498c10"}, {"field": ["source_sha256"], "value": "28cdd97d7fec270844e5ec35f6a8428a0b09a29aaf3a9930960a1fb2507b5e9b"}, {"field": ["source_bytes"], "value": 14346}, {"field": ["object"], "value": {"bytes": 491696, "sha256": "1aff18eefa24ecb6f9af9412f97bb9d94ff74a92924f5059661bd1ee9de69a8d", "git_blob": "11eedeb0119b73067d7b15710e0a66b8da91e8df"}}, {"field": ["object_sha256"], "value": "1aff18eefa24ecb6f9af9412f97bb9d94ff74a92924f5059661bd1ee9de69a8d"}, {"field": ["object_bytes"], "value": 491696}, {"field": ["actual"], "value": {"source_commit": "8e3759579c240787f392aa9b91dad8bb6b321864", "source_tree": "bbcb53489ce32b3113455fd7ecc40d2bd8addd5f", "operations_parent": "02ed3a3d5bab72959c77dd891c8124030bade41e", "run_id": 52047084679, "job_id": 160929140300, "run_attempt": 1, "branch": "research/41ada-native-sample-unit-continuation-first-compile", "workflow_path": ".github/workflows/research-41ada-native-sample-unit-continuation-first-compile.yml", "event": "push", "conclusion": "success"}}, {"field": ["source_commit"], "value": "8e3759579c240787f392aa9b91dad8bb6b321864"}, {"field": ["run_id"], "value": 52047084679}, {"field": ["job_id"], "value": 160929140300}, {"field": ["attempt"], "value": 1}, {"field": ["compile"], "value": {"status": "COMPILER_SUCCESS", "returncode": 0, "receipt_sha256": "627737c163b7e0b6129f653720538bf468d28f0817109180a85597662ddd3bb8", "wall_seconds": 0.6173215739999591, "timeout_seconds": 60, "address_space_limit_bytes": 8589934592, "strict_warnings": True, "threads": 1, "stack_kib": 262144}}, {"field": ["official_kernel"], "value": {"status": "PASS", "returncode": 0, "seconds": 0.21721316700001125, "command": ["/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker", "--verbose", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation"], "receipt": {"path": "raw_exports/separate_kernel_receipt.raw", "bytes": 1435, "sha256": "1fa6f9500b937c355ed1199cd56bc500ad3db18dfd15f613af6472d358b6557a", "git_blob": "57195a842a31995003a4f538e9abd7e5ab68279e"}, "log": {"path": "raw_exports/official_kernel_log.raw", "bytes": 88, "sha256": "d0b2574e723e8057343b6d3fa5004f436eeee2b0cb4b23757f74dac0b934953a", "git_blob": "8ec70732aac4909424c5d52c9d5166696f05fad8"}, "same_object": True, "source_recompile": False}}, {"field": ["imported_axiom_audit"], "value": {"status": "PASS", "returncode": 0, "seconds": 0.2158997520000412, "command": ["/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean", "-j1", "-s262144", "-DwarningAsError=true", "/workspace/scratch/41adaf5a294f/native_sample_unit_continuation/first_compile/official_gate/transport_kernel_verification/NativeSampleUnitContinuation/attempt_0001/AxiomAudit.lean"], "receipt": {"path": "raw_exports/separate_axiom_receipt.raw", "bytes": 1563, "sha256": "d9026178bcb4b8876f18e0b8d6c324606d1801c87cd3c015301ff74b0d776171", "git_blob": "d5ec3245306810ab7c2b2b038d6eb1618922a362"}, "log": {"path": "raw_exports/imported_axiom_log.raw", "bytes": 458, "sha256": "2ed921665fcd303a206bcc5c69796ec028f9842b340a80455ac3c2e84607edf3", "git_blob": "44cdfae85d842b3f2e2b53e2855cc2beac0ce571"}, "query": {"path": "raw_exports/imported_axiom_source.raw", "bytes": 415, "sha256": "060d3bbe13208e8803289a46be276674bc7f7bb00babcba43c8d62f92a17fdae", "git_blob": "ffddc13b85a5724f289110ca680917b0a6755076"}, "query_invocations": 1, "endpoints": 3, "ordered_axioms": [{"endpoint": "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_call_exact", "axioms": ["propext", "Quot.sound"]}, {"endpoint": "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_preserves_same_assignment", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, {"endpoint": "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_trace_preserves_same_assignment", "axioms": ["propext", "Classical.choice", "Quot.sound"]}]}}, {"field": ["ordered_axioms"], "value": {"Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_call_exact": ["propext", "Quot.sound"], "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_preserves_same_assignment": ["propext", "Classical.choice", "Quot.sound"], "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_trace_preserves_same_assignment": ["propext", "Classical.choice", "Quot.sound"]}}, {"field": ["accepted_dependencies"], "value": 38}, {"field": ["required_dependencies"], "value": 38}, {"field": ["complete_target_closure"], "value": 39}, {"field": ["physical_import_paths"], "value": 76}, {"field": ["original_protected_inputs"], "value": 117}, {"field": ["actual_compile_protection_entries"], "value": 118}, {"field": ["official_protection_entries"], "value": 140}, {"field": ["accepted_imports_unchanged"], "value": True}, {"field": ["protected_inputs_unchanged"], "value": True}, {"field": ["new_target_compilations"], "value": 1}, {"field": ["official_replays"], "value": 1}, {"field": ["fresh_imported_axiom_audits"], "value": 1}, {"field": ["fresh_endpoint_audits"], "value": 3}, {"field": ["accepted_import_compiles"], "value": 0}, {"field": ["accepted_import_replays"], "value": 0}, {"field": ["source_recompile"], "value": False}, {"field": ["original_log_requests"], "value": 1}, {"field": ["decoder_invocations"], "value": 1}, {"field": ["archive_requests"], "value": 0}, {"field": ["original_and_decoder_permanently_closed"], "value": True}, {"field": ["full_kernel_acceptance"], "value": True}, {"field": ["root_full_acceptance"], "value": True}, {"field": ["primary_review"], "value": {"commit": "fe5bd1b87af4a53491069915c5238be101261492", "checks": 81, "bytes": 2655, "sha256": "49344e1aeb56e53cfbb21e0cc8e0236324c148aa94cd53e0f8690d6581007eba", "git_blob": "6aa83262869ce2662c328fa0a02c1b8f99897612"}}, {"field": ["independent_review"], "value": {"commit": "e5573cfdb98f424f40b997873ba008b86356a7c8", "bytes": 15164, "sha256": "b2ea97a4b85a88391f510282577aa27e441b4890ebc7637f8f2fcf1265f51ccc", "git_blob": "5cc78db5d6e6cdf918a718f5c0ded21186c877b0", "successful_comparisons": 2279, "retained_resolved_reviewer_selector_failures": 1, "current_unresolved_findings": 0}}, {"field": ["Root_peer_consumer_checks"], "value": 45}, {"field": ["Root_exact_peer_paths"], "value": 67}, {"field": ["custody"], "value": {"commit": "28f999922cdb9bcb7b786ddde3bebce75e874b35", "tree": "1713591f06197a0d9e3076a3d3f17a61eacdac75", "prefix": "reproduction/actual196_native_sample_unit_continuation_41ada/original_first_compile_52047084679/complete_custody", "manifest": {"bytes": 17546, "sha256": "424c5e0ac92a67ed11b7a2f786b4f588c31c321fa058e59963d6bf8b2fd6bd9a", "git_blob": "2b327f98854764e56ecf029d43aad31f60c6b6f4"}, "decoded": {"bytes": 1990961, "sha256": "334b19a4bd61415a35039a8bc80494a52932c2abe883b48461ca532de2710d91", "git_blob": "87065101dcb0abf14227e6bb5e8ef319374193de"}, "raw_original": {"bytes": 1488655, "sha256": "d9ba77a041cd1dc62426b0f7481cc8deb0184b9560119124fc876d25a37f6d38", "git_blob": "06e0bdf70e032b9fadb1e894279bd8f287f41338"}}}, {"field": ["scope"], "value": ["Finite successful sample calls are modeled on the supplied pool, label and numeric/outer caches. The compiled source does not authenticate an actual Python execution.", "An outer positive/negative duplicate requires no receipt and no label certificate, emits the empty delta and leaves the cache unchanged.", "A new outer sample checks the acceptance call, finite label certificate and polarity-selected semantic-facts membership, then appends its returned-ID signed singleton after the ordered acceptance delta. An acceptance-cache hit still appends this unit.", "The exact-call endpoint derives returned-ID positivity and agreement only on an outer-cache miss; it does not assume a globally positive pool.", "Both preservation endpoints retain FactsSound M facts, the same M/rc/x/pool/label, numeric-cache validation, successful finite checks and prior satisfaction by truthAssignment (Meaning M rc x) composed with label.", "The trace endpoint extends that same assignment over the ordered concatenation and preserves final numeric-cache validation. It is not a claim about every arbitrary satisfying assignment.", "Actual cache and allocator authenticity, raw-word conversion, exception behavior, solver state, negative integer-chain validation and native positive-fact provenance remain external.", "No invariant/DFA existence, complete native-CNF equality, actual caller runtime admission or P196 resolution is claimed."]}, {"field": ["FactsSound_remains_explicit"], "value": True}, {"field": ["same_M_rc_x_pool_label_and_assignment"], "value": True}, {"field": ["actual_capture_authenticity_proved"], "value": False}, {"field": ["allocator_authenticity_proved"], "value": False}, {"field": ["whole_native_CNF_equivalence_claimed"], "value": False}, {"field": ["invariant_or_DFA_existence_claimed"], "value": False}, {"field": ["native_enablement"], "value": False}, {"field": ["nonblocking_caption_finding"], "value": "Saved compiled-only report caption says two endpoints; actual lists, query, raw audit and final receipt each correctly contain three. Original bytes preserved."}, {"field": ["local_materialization"], "value": {"status": "DEFERRED_EXPLICIT_OFFLINE_ENVIRONMENT", "Git_complete_custody_verified": True, "Library_backup_pending": True}}, {"field": ["P196"], "value": "UNRESOLVED"}], "plan_sha_field": "sample_unit_full_acceptance_sha256"}]
COUNTS = __MIXED_COUNTS__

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
         'All 42 current imports and both genuine direct FULL records required')
    donor_plan = pinned(package, DONOR['plan'])
    old_inventory = pinned(package, DONOR['inventory'])
    old_requirements = pinned(package, DONOR['requirements'])
    old_index = pinned(package, DONOR['checkout_index'])
    pinned(package, DONOR['source_manifest'])
    need(donor_plan['module'] == DIRECT[0] and donor_plan['accepted_dependencies'] == 40 and
         donor_plan['required_dependencies'] == 40 and donor_plan['target_closure'] == 41 and
         donor_plan['protected_paths'] == 123 and donor_plan['distinct_payloads'] == 120 and
         donor_plan['checkout_payload_count'] == 90 and
         plan['donor_operations']['commit'] == DONOR_COMMIT,
         'Exact inherited Seeded operations metadata; target acceptance comes only from the separate current FULL')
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
         root_api['independent_review_commit'] == SOURCE_API_COMMIT and
         root_api['prospective_imports'] == 42 and root_api['prospective_closure'] == 43 and
         root_api['live_dependency_state_separate'] is True and
         all(root_api['independent_review'][key] == SOURCE_API[key] for key in ['bytes','sha256','git_blob']) and
         plan['source_Root_API_adoption_sha256'] == ROOT_API['sha256'] and
         plan['source_API_Root_adoption']['commit'] == ROOT_API_COMMIT,
         'Exact current Root narrow source/API adoption; activation remains independently gated')
    union = pinned(package, UNION)
    need(plan['historical_dependency_union_source_commit'] == HISTORICAL_UNION_SOURCE_COMMIT and
         union['schema'] == 'p196-mixed-seeded-current-incomplete-import-inventory-v1' and
         union['status'] == '41_GENUINE_FULL_IMPORTS_ONE_PENDING_NO_ACTIVATION' and
         union['module'] == MODULE and union['direct_p196_imports'] == DIRECT and
         union['genuine_FULL_imports'] == 41 and union['pending_FULL_imports'] == 1 and
         union['prospective_imports'] == 42 and union['total_closure'] == 43 and
         len(union['modules']) == 41 and len(union['pending_modules']) == 1 and
         union['pending_modules'][0]['module'] == DIRECT[0] and
         union['pending_modules'][0]['actual_FULL'] is None and
         union['source_freeze_history'] == {'genuine_FULL_imports':40,
             'pending_FULL_imports':['NativeSeededEdgeTrace','NativeSampleUnitContinuation'],
             'records_unchanged':True} and
         plan['dependency_union_sha256'] == UNION['sha256'],
         'Exact historical 41-plus-one preparation inventory; current FULLs are checked separately')
    inventory = read(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    need(inventory['module'] == MODULE and inventory['direct_p196_imports'] == DIRECT and
         inventory['direct_standard_imports'] == [] and
         inventory['accepted_dependency_modules'] == inventory['required_dependency_modules'] == COUNTS['imports'] and
         inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == COUNTS['closure'],
         'Exact current 42-import inventory')
    by_name = {row['module']:row for row in inventory['modules']}
    old_by_name = {row['module']:row for row in old_inventory['modules']}
    need(len(by_name) == len(inventory['modules']) == 42 and len(old_by_name) == 40 and
         set(by_name) == set(old_by_name) | set(DIRECT) and
         all(by_name.get(name) == row for name,row in old_by_name.items()),
         'All 40 accepted donor rows retained exactly; only two current FULL targets appended')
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
    need(accepted['schema'] == 'p196-native-seeded-learner-trace-accepted-imports-v1' and
         accepted['status'] == 'FROZEN_42_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS' and
         accepted['accepted_dependency_modules'] == accepted['required_dependency_modules'] == 42 and
         accepted['pending_full_dependency_modules'] == 0 and accepted['target_closure_modules'] == 43 and
         len(expected_imports) == 84 and accepted['protected_files'] == expected_imports,
         'Exactly 84 accepted source/object paths')
    requirements = read(package, 'requirements.json', plan['requirements_sha256'])
    additions = read(package, 'restoration_additions.json', plan['restoration_additions_sha256'])
    need(requirements['schema'] == 'p196-native-seeded-learner-trace-restoration-requirements-v1' and
         requirements['status'] == 'BOUND_EXACT_ACCEPTED_IMPORTS' and
         requirements['accepted_dependencies'] == requirements['required_dependencies'] == 42 and
         requirements['pending_full_dependencies'] == 0 and requirements['target_closure'] == 43 and
         requirements['source_api_review_pending'] is False and requirements['direct_full_acceptance_pending'] is False and
         requirements['artifacts'] == old_requirements['artifacts'] and requirements['runtime'] == old_requirements['runtime'],
         'Unchanged accepted runtime and artifact identities')
    old_paths = {row['path']:row for row in old_requirements['destinations']}
    paths = {row['path']:row for row in requirements['destinations']}
    need(len(old_paths) == 123 and len(old_requirements['contents']) == 120 and
         len(paths) == len(requirements['destinations']) == COUNTS['protected_paths'] and
         all(paths.get(path) == row for path,row in old_paths.items()) and
         all(requirements['contents'].get(key) == value for key,value in old_requirements['contents'].items()),
         'All 123 inherited destinations and 120 payload locators unchanged')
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
    need(inputs['schema'] == 'p196-native-seeded-learner-trace-execution-inputs-v1' and
         inputs['status'] == 'FROZEN_FULL_IMPORTS_AND_SAME_LABEL_SOURCE' and
         inputs['module'] == MODULE and inputs['source_sha256'] == SOURCE_PIN['sha256'] and
         inputs['source_bytes'] == SOURCE_PIN['bytes'] and inputs['dependency_count'] == 42 and
         inputs['complete_closure_count'] == 43 and inputs['protected_files'] == expected_files and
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
         len(old_index['entries']) == 90 and all(entries.get(row['sha256']) == row for row in old_index['entries']) and
         index['git_tree'] == plan['checkout_payload_tree'] and index['origin_requirements']['sha256'] == plan['requirements_sha256'] and
         sum(row['bytes'] for row in entries.values()) == plan['checkout_payload_bytes'] == COUNTS['checkout_bytes'] and
         max(row['bytes'] for row in entries.values()) == plan['checkout_maximum_payload_bytes'] == COUNTS['checkout_maximum'],
         'All 90 inherited checkout payloads plus exact current additions and derived byte totals')
    return {'schema':'p196-native-seeded-learner-trace-actual-dependency-readback-v1',
            'status':'PASS_EXACT_ACCEPTED_SEEDED_AND_SAMPLE_UNIT_FULL_MIXED_LEARNER_IMPORT_BINDING',
            'accepted_dependency_modules':42,'complete_target_closure':43,
            'protected_paths':COUNTS['protected_paths'],'distinct_payloads':COUNTS['distinct_payloads'],
            'accepted_module_pins':pins,'source_api_review_sha256':SOURCE_API['sha256'],
            'source_Root_API_adoption_sha256':ROOT_API['sha256'],'dependency_union_sha256':UNION['sha256'],
            'seeded_full_acceptance_sha256':plan['seeded_full_acceptance_sha256'],
            'sample_unit_full_acceptance_sha256':plan['sample_unit_full_acceptance_sha256'],
            'old_import_compiles':0,'old_proof_replays':0,'old_validator_invocations':0,
            'compiler_calls':0,'checker_calls':0,'restoration_calls':0,'native_enablement':False}
