#!/usr/bin/env python3
"""Bind the genuine SampleUnit FULL record and the independent Root source API for the current two sample-facts endpoints."""
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path("/workspace/scratch/41adaf5a294f")
MODULE = "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleFactsCertificate"
SOURCE_PIN = {"bytes": 6779, "sha256": "10747b7597474b4a09742b631e9dd053f68a0bb37b7579a6625ab17b0ce38bc1", "git_blob": "6ebd9d20664b07676b37ec98519c71a7a693d04d"}
SOURCE_COMMIT = "3f7f3d9510f6aff7924ca999ab9d5855449264bb"
SOURCE_API = {"path": "compile_source/independent_source_API_review.json", "mode": "100644", "bytes": 3823, "sha256": "55b14fe815b0d00a5eb393881eeab41239605260155299e9a712f9844afd94ae", "git_blob": "87f62acd76a3cf1c0d857a4452cc7ee9fd046c3d"}
ROOT_API = {"path": "reference/current_source_Root_API_review.json", "mode": "100644", "bytes": 3823, "sha256": "55b14fe815b0d00a5eb393881eeab41239605260155299e9a712f9844afd94ae", "git_blob": "87f62acd76a3cf1c0d857a4452cc7ee9fd046c3d"}
SOURCE_API_COMMIT = "b5ee8aee397e8220b62ab3640c4a55be3bb54d1c"
ROOT_API_COMMIT = "b5ee8aee397e8220b62ab3640c4a55be3bb54d1c"
DONOR_MODULE = "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation"
DONOR_COMMIT = "02ed3a3d5bab72959c77dd891c8124030bade41e"
DONOR = {"plan": {"path": "reference/accepted_sample_unit_operations_metadata/plan.json", "mode": "100644", "bytes": 11952, "sha256": "e3a9fd420970b82cab2e7981eec74485f91666e879d652d682085c43be7b6888", "git_blob": "0a2238b78b3d393f0d8ce0f32b52538c4324ace4"}, "inventory": {"path": "reference/accepted_sample_unit_operations_metadata/inventory.json", "mode": "100644", "bytes": 43753, "sha256": "873a3f92b60e8240a5e838f1b492a128c9c8882ee09365366bf8fa97ccd447fa", "git_blob": "afd8be20e724f6f87652294482577833addbe07f"}, "requirements": {"path": "reference/accepted_sample_unit_operations_metadata/requirements.json", "mode": "100644", "bytes": 105043, "sha256": "70c91f2ee229581f270e40686ec2057194f73e6c493834995cef46d4b79588dc", "git_blob": "3f2a6092472ae0648496a5f11e562784eca3586f"}, "checkout_index": {"path": "reference/accepted_sample_unit_operations_metadata/checkout_index.json", "mode": "100644", "bytes": 16092, "sha256": "f5e999df72f00ad0aa9ca7e120ce46514b41fd236abe32ef203a15c32ba189a9", "git_blob": "dc68455fd3006cf3bc14ad9ac05b071f0aaf8c89"}, "source_manifest": {"path": "reference/accepted_sample_unit_operations_metadata/source_manifest.json", "mode": "100644", "bytes": 195321, "sha256": "1b89885da6144d750bec695dd1cf0ff8c6d9b90a7f1b346c420732993cfa8b04", "git_blob": "9028f1ca01088c0e829081dc528de2f40e1f21d7"}}
FULLS = [{"path": "reference/native_sample_unit_full_acceptance.json", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation", "commit": "2cb29d9c6ce712be39f4b7baa6e3c860f2a9fac9", "bytes": 10219, "sha256": "a9265f69c2c0caef1df1b3809934c84531d2fed5e30923fbff90e7c1856ba984", "git_blob": "8273e8746f737865b95c2e5594606ad94f1ce905", "genuine_full": True, "plan_sha_field": "native_sample_unit_full_acceptance_sha256", "module_identity": {"source_sha256": "28cdd97d7fec270844e5ec35f6a8428a0b09a29aaf3a9930960a1fb2507b5e9b", "source_bytes": 14346, "source_git_blob": "e7590e2c680a2ab4751489be7b92301a935e55d6", "object_sha256": "1aff18eefa24ecb6f9af9412f97bb9d94ff74a92924f5059661bd1ee9de69a8d", "object_bytes": 491696, "object_git_blob": "11eedeb0119b73067d7b15710e0a66b8da91e8df"}, "direct_p196_imports": ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement"], "required_fields": [{"field": ["schema"], "value": "p196.root.native_sample_unit_continuation.actual_FULL_acceptance.v1"}, {"field": ["status"], "value": "FULL_ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_KERNEL_FRESH_THREE_ENDPOINT_AXIOMS"}, {"field": ["acceptance_status"], "value": "ACCEPTED_ORIGINAL"}, {"field": ["module"], "value": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation"}, {"field": ["module_count"], "value": 1}, {"field": ["endpoint_count"], "value": 3}, {"field": ["endpoints"], "value": ["Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_call_exact", "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_preserves_same_assignment", "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_trace_preserves_same_assignment"]}, {"field": ["source"], "value": {"bytes": 14346, "sha256": "28cdd97d7fec270844e5ec35f6a8428a0b09a29aaf3a9930960a1fb2507b5e9b", "git_blob": "e7590e2c680a2ab4751489be7b92301a935e55d6"}}, {"field": ["source_preparation_commit"], "value": "3ca2d2cdc471e069bdf6bbb81b9b468cc0498c10"}, {"field": ["source_sha256"], "value": "28cdd97d7fec270844e5ec35f6a8428a0b09a29aaf3a9930960a1fb2507b5e9b"}, {"field": ["source_bytes"], "value": 14346}, {"field": ["object"], "value": {"bytes": 491696, "sha256": "1aff18eefa24ecb6f9af9412f97bb9d94ff74a92924f5059661bd1ee9de69a8d", "git_blob": "11eedeb0119b73067d7b15710e0a66b8da91e8df"}}, {"field": ["object_sha256"], "value": "1aff18eefa24ecb6f9af9412f97bb9d94ff74a92924f5059661bd1ee9de69a8d"}, {"field": ["object_bytes"], "value": 491696}, {"field": ["actual"], "value": {"source_commit": "8e3759579c240787f392aa9b91dad8bb6b321864", "source_tree": "bbcb53489ce32b3113455fd7ecc40d2bd8addd5f", "operations_parent": "02ed3a3d5bab72959c77dd891c8124030bade41e", "run_id": 52047084679, "job_id": 160929140300, "run_attempt": 1, "branch": "research/41ada-native-sample-unit-continuation-first-compile", "workflow_path": ".github/workflows/research-41ada-native-sample-unit-continuation-first-compile.yml", "event": "push", "conclusion": "success"}}, {"field": ["source_commit"], "value": "8e3759579c240787f392aa9b91dad8bb6b321864"}, {"field": ["run_id"], "value": 52047084679}, {"field": ["job_id"], "value": 160929140300}, {"field": ["attempt"], "value": 1}, {"field": ["compile"], "value": {"status": "COMPILER_SUCCESS", "returncode": 0, "receipt_sha256": "627737c163b7e0b6129f653720538bf468d28f0817109180a85597662ddd3bb8", "wall_seconds": 0.6173215739999591, "timeout_seconds": 60, "address_space_limit_bytes": 8589934592, "strict_warnings": True, "threads": 1, "stack_kib": 262144}}, {"field": ["official_kernel"], "value": {"status": "PASS", "returncode": 0, "seconds": 0.21721316700001125, "command": ["/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker", "--verbose", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation"], "receipt": {"path": "raw_exports/separate_kernel_receipt.raw", "bytes": 1435, "sha256": "1fa6f9500b937c355ed1199cd56bc500ad3db18dfd15f613af6472d358b6557a", "git_blob": "57195a842a31995003a4f538e9abd7e5ab68279e"}, "log": {"path": "raw_exports/official_kernel_log.raw", "bytes": 88, "sha256": "d0b2574e723e8057343b6d3fa5004f436eeee2b0cb4b23757f74dac0b934953a", "git_blob": "8ec70732aac4909424c5d52c9d5166696f05fad8"}, "same_object": True, "source_recompile": False}}, {"field": ["imported_axiom_audit"], "value": {"status": "PASS", "returncode": 0, "seconds": 0.2158997520000412, "command": ["/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean", "-j1", "-s262144", "-DwarningAsError=true", "/workspace/scratch/41adaf5a294f/native_sample_unit_continuation/first_compile/official_gate/transport_kernel_verification/NativeSampleUnitContinuation/attempt_0001/AxiomAudit.lean"], "receipt": {"path": "raw_exports/separate_axiom_receipt.raw", "bytes": 1563, "sha256": "d9026178bcb4b8876f18e0b8d6c324606d1801c87cd3c015301ff74b0d776171", "git_blob": "d5ec3245306810ab7c2b2b038d6eb1618922a362"}, "log": {"path": "raw_exports/imported_axiom_log.raw", "bytes": 458, "sha256": "2ed921665fcd303a206bcc5c69796ec028f9842b340a80455ac3c2e84607edf3", "git_blob": "44cdfae85d842b3f2e2b53e2855cc2beac0ce571"}, "query": {"path": "raw_exports/imported_axiom_source.raw", "bytes": 415, "sha256": "060d3bbe13208e8803289a46be276674bc7f7bb00babcba43c8d62f92a17fdae", "git_blob": "ffddc13b85a5724f289110ca680917b0a6755076"}, "query_invocations": 1, "endpoints": 3, "ordered_axioms": [{"endpoint": "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_call_exact", "axioms": ["propext", "Quot.sound"]}, {"endpoint": "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_preserves_same_assignment", "axioms": ["propext", "Classical.choice", "Quot.sound"]}, {"endpoint": "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_trace_preserves_same_assignment", "axioms": ["propext", "Classical.choice", "Quot.sound"]}]}}, {"field": ["ordered_axioms"], "value": {"Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_call_exact": ["propext", "Quot.sound"], "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_preserves_same_assignment": ["propext", "Classical.choice", "Quot.sound"], "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_trace_preserves_same_assignment": ["propext", "Classical.choice", "Quot.sound"]}}, {"field": ["accepted_dependencies"], "value": 38}, {"field": ["required_dependencies"], "value": 38}, {"field": ["complete_target_closure"], "value": 39}, {"field": ["physical_import_paths"], "value": 76}, {"field": ["original_protected_inputs"], "value": 117}, {"field": ["actual_compile_protection_entries"], "value": 118}, {"field": ["official_protection_entries"], "value": 140}, {"field": ["accepted_imports_unchanged"], "value": True}, {"field": ["protected_inputs_unchanged"], "value": True}, {"field": ["new_target_compilations"], "value": 1}, {"field": ["official_replays"], "value": 1}, {"field": ["fresh_imported_axiom_audits"], "value": 1}, {"field": ["fresh_endpoint_audits"], "value": 3}, {"field": ["accepted_import_compiles"], "value": 0}, {"field": ["accepted_import_replays"], "value": 0}, {"field": ["source_recompile"], "value": False}, {"field": ["original_log_requests"], "value": 1}, {"field": ["decoder_invocations"], "value": 1}, {"field": ["archive_requests"], "value": 0}, {"field": ["original_and_decoder_permanently_closed"], "value": True}, {"field": ["full_kernel_acceptance"], "value": True}, {"field": ["root_full_acceptance"], "value": True}, {"field": ["primary_review"], "value": {"commit": "fe5bd1b87af4a53491069915c5238be101261492", "checks": 81, "bytes": 2655, "sha256": "49344e1aeb56e53cfbb21e0cc8e0236324c148aa94cd53e0f8690d6581007eba", "git_blob": "6aa83262869ce2662c328fa0a02c1b8f99897612"}}, {"field": ["independent_review"], "value": {"commit": "e5573cfdb98f424f40b997873ba008b86356a7c8", "bytes": 15164, "sha256": "b2ea97a4b85a88391f510282577aa27e441b4890ebc7637f8f2fcf1265f51ccc", "git_blob": "5cc78db5d6e6cdf918a718f5c0ded21186c877b0", "successful_comparisons": 2279, "retained_resolved_reviewer_selector_failures": 1, "current_unresolved_findings": 0}}, {"field": ["Root_peer_consumer_checks"], "value": 45}, {"field": ["Root_exact_peer_paths"], "value": 67}, {"field": ["custody"], "value": {"commit": "28f999922cdb9bcb7b786ddde3bebce75e874b35", "tree": "1713591f06197a0d9e3076a3d3f17a61eacdac75", "prefix": "reproduction/actual196_native_sample_unit_continuation_41ada/original_first_compile_52047084679/complete_custody", "manifest": {"bytes": 17546, "sha256": "424c5e0ac92a67ed11b7a2f786b4f588c31c321fa058e59963d6bf8b2fd6bd9a", "git_blob": "2b327f98854764e56ecf029d43aad31f60c6b6f4"}, "decoded": {"bytes": 1990961, "sha256": "334b19a4bd61415a35039a8bc80494a52932c2abe883b48461ca532de2710d91", "git_blob": "87065101dcb0abf14227e6bb5e8ef319374193de"}, "raw_original": {"bytes": 1488655, "sha256": "d9ba77a041cd1dc62426b0f7481cc8deb0184b9560119124fc876d25a37f6d38", "git_blob": "06e0bdf70e032b9fadb1e894279bd8f287f41338"}}}, {"field": ["scope"], "value": ["Finite successful sample calls are modeled on the supplied pool, label and numeric/outer caches. The compiled source does not authenticate an actual Python execution.", "An outer positive/negative duplicate requires no receipt and no label certificate, emits the empty delta and leaves the cache unchanged.", "A new outer sample checks the acceptance call, finite label certificate and polarity-selected semantic-facts membership, then appends its returned-ID signed singleton after the ordered acceptance delta. An acceptance-cache hit still appends this unit.", "The exact-call endpoint derives returned-ID positivity and agreement only on an outer-cache miss; it does not assume a globally positive pool.", "Both preservation endpoints retain FactsSound M facts, the same M/rc/x/pool/label, numeric-cache validation, successful finite checks and prior satisfaction by truthAssignment (Meaning M rc x) composed with label.", "The trace endpoint extends that same assignment over the ordered concatenation and preserves final numeric-cache validation. It is not a claim about every arbitrary satisfying assignment.", "Actual cache and allocator authenticity, raw-word conversion, exception behavior, solver state, negative integer-chain validation and native positive-fact provenance remain external.", "No invariant/DFA existence, complete native-CNF equality, actual caller runtime admission or P196 resolution is claimed."]}, {"field": ["FactsSound_remains_explicit"], "value": True}, {"field": ["same_M_rc_x_pool_label_and_assignment"], "value": True}, {"field": ["actual_capture_authenticity_proved"], "value": False}, {"field": ["allocator_authenticity_proved"], "value": False}, {"field": ["whole_native_CNF_equivalence_claimed"], "value": False}, {"field": ["invariant_or_DFA_existence_claimed"], "value": False}, {"field": ["native_enablement"], "value": False}, {"field": ["nonblocking_caption_finding"], "value": "Saved compiled-only report caption says two endpoints; actual lists, query, raw audit and final receipt each correctly contain three. Original bytes preserved."}, {"field": ["local_materialization"], "value": {"status": "DEFERRED_EXPLICIT_OFFLINE_ENVIRONMENT", "Git_complete_custody_verified": True, "Library_backup_pending": True}}, {"field": ["P196"], "value": "UNRESOLVED"}], "actual_full_receipt_preserved_exactly": True, "current_new_target_limits_remain": {"timeout_per_stage": 60, "address_space_limit_bytes": 8589934592, "lean_threads": 1, "stack_kib": 262144, "warning_as_error": True}}]
DIRECT = ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation"]
ENDPOINTS = ["Agent104.DFASafety.NativeCNF.NativeSampleFactsCertificate.checked_sample_facts_sound", "Agent104.DFASafety.NativeCNF.NativeSampleFactsCertificate.checked_certified_sample_trace"]
COUNTS = {"imports": 39, "closure": 40, "protected_paths": 126, "distinct_payloads": 122, "new_destinations": 9, "checkout_payloads": 92, "checkout_bytes": 10095051, "checkout_maximum": 3154488, "compile_protections": 127, "official_protections": 149}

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
         'All 39 current imports and the genuine direct SampleUnit FULL record required')
    donor_plan = pinned(package, DONOR['plan'])
    old_inventory = pinned(package, DONOR['inventory'])
    old_requirements = pinned(package, DONOR['requirements'])
    old_index = pinned(package, DONOR['checkout_index'])
    pinned(package, DONOR['source_manifest'])
    need(donor_plan['module'] == DONOR_MODULE and donor_plan['accepted_dependencies'] == 38 and
         donor_plan['required_dependencies'] == 38 and donor_plan['target_closure'] == 39 and
         donor_plan['protected_paths'] == 117 and donor_plan['distinct_payloads'] == 115 and
         donor_plan['checkout_payload_count'] == 85 and
         plan['donor_operations']['commit'] == DONOR_COMMIT,
         'Exact accepted SampleUnit operations metadata; no historical validator invocation')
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
             'The exact genuine direct FULL record is a current plan and dispatch input')
        direct.append(descriptor['module'])
    need(direct == DIRECT, 'Exact one direct import in source order')
    api = pinned(package, SOURCE_API)
    for key, expected in {"status": "PASS_NATIVE_SAMPLE_FACTS_CERTIFICATE_SOURCE_API", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleFactsCertificate", "source_sha256": "10747b7597474b4a09742b631e9dd053f68a0bb37b7579a6625ab17b0ce38bc1", "source_git_blob": "6ebd9d20664b07676b37ec98519c71a7a693d04d", "source_bytes": 6779, "endpoint_count": 2, "endpoints": ["Agent104.DFASafety.NativeCNF.NativeSampleFactsCertificate.checked_sample_facts_sound", "Agent104.DFASafety.NativeCNF.NativeSampleFactsCertificate.checked_certified_sample_trace"], "accepted_dependency_modules": 38, "pending_full_dependency_modules": 1, "required_dependency_modules": 39, "target_closure": 40, "import_inventory_sha256": "8914328eff702b84cb0435a186b62a496b2842d2b1acda3df6baca6619334496", "proof_api_sha256": "074ca1ff7b4439cf86da96b187ca63c7dda0138c3bd556d06cffd3d5c645400d", "semantic_contract_sha256": "bbea642bd82c21e6d363930c3e4861f7589fc9044b688346bbc9dc637e623659", "source_mapping_sha256": "54e2f45f46aba411e36d0dcf5ba008cebbd61c3ba8a5e1035d2633393e204f37", "source_manifest_sha256": "8810409b740015b4231f31de998c5fcd4fa1dc7a17e48024c77f651769008b50", "exact_current_FactsSound_derived": True, "all_five_fact_fields_bound": True, "ordered_facts_and_duplicates_preserved": True, "irrelevant_fact_fields_empty_checked": True, "accepted_forward_chain_API_reused": True, "accepted_bad_chain_API_reused": True, "chain_induction_reproved": False, "exact_seed_acceptance_explicit": True, "Closed_M_explicit": True, "Safe_M_explicit": True, "positive_time_negative_boundary_preserved": True, "native_singleton_negative_chain_sufficient": False, "initial_palindrome_alone_sufficient": False, "same_M": True, "same_facts": True, "same_pool": True, "same_label": True, "same_old_assignment": True, "native_guard_equivalence_claimed": False, "integer_fold_correspondence_claimed": False, "actual_capture_authenticity_derived": False, "whole_native_CNF_equivalence_claimed": False, "accepting_closed_safe_DFA_existence_claimed": False, "source_only": True, "execution_authorized": False, "target_compiled": False, "compiler_calls": 0, "proof_calls": 0, "subject_calls": 0, "original_intake_calls": 0, "decoder_calls": 0, "old_validator_replays": 0, "ref_mutations": 0, "parent_source_API_review_sha256": "3851b0c49d597ea4022a1be90b5f04bf9faa057cbf121dff4c7750048d96666c", "parent_Root_source_API_adoption_sha256": "d9ee859401be58ac4081b8a1917582c174cbb73efca5e93efa270bfc5acc0c83"}.items():
        need(key in api and type(api[key]) is type(expected) and api[key] == expected,
             'Exact source-freeze field from the genuine independent Root review')
    need(api['reviewed_commit'] == SOURCE_COMMIT and api['module'] == MODULE and
         api['endpoints'] == ENDPOINTS == plan['endpoints'] and
         api['current_source_comparisons'] == 22 and api['current_comparisons_all_pass'] is True and
         api['semantic_obligations'] == 10 and api['unresolved_findings'] == [] and
         api['all_38_inherited_dependency_rows_exact'] is True and
         api['source_only'] is True and api['actual_object'] is None and
         api['full_kernel_acceptance'] is False and api['P196'] == 'UNRESOLVED',
         'Current two-endpoint source review; its 38 plus one pending inventory is historical source-freeze evidence')
    root_api = pinned(package, ROOT_API)
    need(root_api == api and SOURCE_API_COMMIT == ROOT_API_COMMIT and
         {key:ROOT_API[key] for key in ['bytes','sha256','git_blob']} ==
         {key:SOURCE_API[key] for key in ['bytes','sha256','git_blob']} and
         plan['source_Root_API_review_sha256'] == ROOT_API['sha256'] and
         plan['source_API_Root_review']['commit'] == ROOT_API_COMMIT,
         'Two exact custody aliases of one independent Root source review; no separate adoption is claimed')
    inventory = read(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    need(inventory['module'] == MODULE and inventory['direct_p196_imports'] == DIRECT and
         inventory['direct_standard_imports'] == [] and
         inventory['accepted_dependency_modules'] == inventory['required_dependency_modules'] == COUNTS['imports'] and
         inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == COUNTS['closure'],
         'Exact current 39-import inventory')
    by_name = {row['module']:row for row in inventory['modules']}
    old_by_name = {row['module']:row for row in old_inventory['modules']}
    need(len(by_name) == len(inventory['modules']) == 39 and len(old_by_name) == 38 and
         set(by_name) == set(old_by_name) | set(DIRECT) and set(DIRECT).isdisjoint(old_by_name) and
         all(by_name.get(name) == row for name,row in old_by_name.items()),
         'All 38 accepted donor rows retained exactly; only the actual SampleUnit pair is added')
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
    need(accepted['schema'] == 'p196-native-sample-facts-certificate-accepted-imports-v1' and
         accepted['status'] == 'FROZEN_39_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS' and
         accepted['accepted_dependency_modules'] == accepted['required_dependency_modules'] == 39 and
         accepted['pending_full_dependency_modules'] == 0 and accepted['target_closure_modules'] == 40 and
         len(expected_imports) == 78 and accepted['protected_files'] == expected_imports,
         'Exactly 78 accepted source/object paths')
    requirements = read(package, 'requirements.json', plan['requirements_sha256'])
    additions = read(package, 'restoration_additions.json', plan['restoration_additions_sha256'])
    need(requirements['schema'] == 'p196-native-sample-facts-certificate-restoration-requirements-v1' and
         requirements['status'] == 'BOUND_EXACT_ACCEPTED_IMPORTS' and
         requirements['accepted_dependencies'] == requirements['required_dependencies'] == 39 and
         requirements['pending_full_dependencies'] == 0 and requirements['target_closure'] == 40 and
         requirements['source_api_review_pending'] is False and requirements['direct_full_acceptance_pending'] is False and
         requirements['artifacts'] == old_requirements['artifacts'] and requirements['runtime'] == old_requirements['runtime'],
         'Unchanged accepted runtime and artifact identities')
    old_paths = {row['path']:row for row in old_requirements['destinations']}
    paths = {row['path']:row for row in requirements['destinations']}
    need(len(old_paths) == 117 and len(old_requirements['contents']) == 115 and
         len(paths) == len(requirements['destinations']) == COUNTS['protected_paths'] and
         all(paths.get(path) == row for path,row in old_paths.items()) and
         all(requirements['contents'].get(key) == value for key,value in old_requirements['contents'].items()),
         'All 117 prior destinations and 115 payload locators unchanged')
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
    need(inputs['schema'] == 'p196-native-sample-facts-certificate-execution-inputs-v1' and
         inputs['status'] == 'FROZEN_FULL_IMPORTS_AND_SAME_LABEL_SOURCE' and
         inputs['module'] == MODULE and inputs['source_sha256'] == SOURCE_PIN['sha256'] and
         inputs['source_bytes'] == SOURCE_PIN['bytes'] and inputs['dependency_count'] == 39 and
         inputs['complete_closure_count'] == 40 and inputs['protected_files'] == expected_files and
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
         len(old_index['entries']) == 85 and all(entries.get(row['sha256']) == row for row in old_index['entries']) and
         index['git_tree'] == plan['checkout_payload_tree'] and index['origin_requirements']['sha256'] == plan['requirements_sha256'] and
         sum(row['bytes'] for row in entries.values()) == plan['checkout_payload_bytes'] == COUNTS['checkout_bytes'] and
         max(row['bytes'] for row in entries.values()) == plan['checkout_maximum_payload_bytes'] == COUNTS['checkout_maximum'],
         'All 85 inherited checkout payloads plus exact current additions and derived byte totals')
    return {'schema':'p196-native-sample-facts-certificate-actual-dependency-readback-v1',
            'status':'PASS_EXACT_ACCEPTED_SAMPLE_UNIT_FULL_SAMPLE_FACTS_IMPORT_BINDING',
            'accepted_dependency_modules':39,'complete_target_closure':40,
            'protected_paths':COUNTS['protected_paths'],'distinct_payloads':COUNTS['distinct_payloads'],
            'accepted_module_pins':pins,'source_api_review_sha256':SOURCE_API['sha256'],
            'source_Root_API_review_sha256':ROOT_API['sha256'],
            'native_cache_trace_full_acceptance_sha256':plan['native_cache_trace_full_acceptance_sha256'],
            'native_finite_label_full_acceptance_sha256':plan['native_finite_label_full_acceptance_sha256'],
            'native_sample_unit_full_acceptance_sha256':plan['native_sample_unit_full_acceptance_sha256'],
            'old_import_compiles':0,'old_proof_replays':0,'old_validator_invocations':0,
            'compiler_calls':0,'checker_calls':0,'restoration_calls':0,'native_enablement':False}
