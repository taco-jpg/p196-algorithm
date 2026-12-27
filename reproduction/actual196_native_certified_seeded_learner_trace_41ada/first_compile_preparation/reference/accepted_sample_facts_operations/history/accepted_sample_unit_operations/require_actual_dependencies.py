#!/usr/bin/env python3
"""Bind exact accepted NativeFiniteLabel and CacheTrace FULL records for the current three sample endpoints."""
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path("/workspace/scratch/41adaf5a294f")
MODULE = "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSampleUnitContinuation"
SOURCE_PIN = {"bytes": 14346, "sha256": "28cdd97d7fec270844e5ec35f6a8428a0b09a29aaf3a9930960a1fb2507b5e9b", "git_blob": "e7590e2c680a2ab4751489be7b92301a935e55d6"}
SOURCE_COMMIT = "3ca2d2cdc471e069bdf6bbb81b9b468cc0498c10"
SOURCE_API = {"path": "compile_source/independent_source_API_review.json", "mode": "100644", "bytes": 4423, "sha256": "3851b0c49d597ea4022a1be90b5f04bf9faa057cbf121dff4c7750048d96666c", "git_blob": "d94055bbbc7ca7590fbd61bf1f95fe5c78822324"}
ROOT_API = {"path": "reference/current_source_Root_API_adoption.json", "mode": "100644", "bytes": 1437, "sha256": "d9ee859401be58ac4081b8a1917582c174cbb73efca5e93efa270bfc5acc0c83", "git_blob": "0dafa0b53c5a8ec3372a9667d8b56cbdfd62b8ab"}
SOURCE_API_COMMIT = "ff3ac5797d1eb318e592cf1ffc0b187359e1b164"
ROOT_API_COMMIT = "b8cb71df8c98f9fca71e2374135f8df5243e4b9c"
DONOR_MODULE = "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement"
DONOR_COMMIT = "fd67cd7b0e969c796da191bd3095a8bd0e65d865"
DONOR = {"plan": {"path": "reference/accepted_finite_trace_operations_metadata/plan.json", "mode": "100644", "bytes": 10606, "sha256": "069f9a35042c26a7f5cfc53895373325429a679ad1a1df65e0b29a40378fea3b", "git_blob": "43cb925ff2315c3f2437e6fbb9c6c636dd6acc80"}, "inventory": {"path": "reference/accepted_finite_trace_operations_metadata/inventory.json", "mode": "100644", "bytes": 43326, "sha256": "e38dd28f3bd2a9a72f1c0c233410c362ae70772172e52d30e27c28901dea062a", "git_blob": "4020a821f201e35fbb9ac96095791ada1e75375b"}, "requirements": {"path": "reference/accepted_finite_trace_operations_metadata/requirements.json", "mode": "100644", "bytes": 99744, "sha256": "18cffea86647403ac97ed3594cd51f148a7bc406962579bae23b83a9738eec09", "git_blob": "a1cd5e988e9aa580a92c2eefa0a9cf5e3fa3b805"}, "checkout_index": {"path": "reference/accepted_finite_trace_operations_metadata/checkout_index.json", "mode": "100644", "bytes": 14902, "sha256": "8feb5a10230643920a8dd32fa163b271014e85ffd5aefbe9f5fc8861095fb976", "git_blob": "fec0717c63c35f3f76316544f6439d7d782240a2"}, "source_manifest": {"path": "reference/accepted_finite_trace_operations_metadata/source_manifest.json", "mode": "100644", "bytes": 160926, "sha256": "a0cc992716918748dae9213ded7bb3f0cec6b8789b234519490f6b8ac14b0d52", "git_blob": "babf4a35c342e1376f323c287227b09a9dfd663c"}}
FULLS = [{"path": "reference/native_cache_trace_full_acceptance.json", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace", "commit": "99f3b361b54d95a500bfc654b206835773e24055", "bytes": 6289, "sha256": "62d68076fa0706cf0b03249ef08fc61d7509fbe87c81ddf40d12212ff0a61e98", "git_blob": "0a8be5a8873ca849712d1d08d13053574a5b70fc", "genuine_full": True, "plan_sha_field": "native_cache_trace_full_acceptance_sha256", "module_identity": {"source_sha256": "aa5bd3cb33f0d76e14697706fe5b1be9377ad5b063e15b23e34928fc36cd0964", "source_bytes": 19540, "source_git_blob": "93dbe7c5239e0651fb818ee9e87e5d7e4648dc53", "object_sha256": "542e5237d20a48346dce90cb31333c62d3d941a8e0c0fb787c6c154d8a9aa02d", "object_bytes": 652088, "object_git_blob": "6d0cfc8c016c76452e08848d71c8477ce109e7dd"}, "direct_p196_imports": ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeEdgeAdmissionBridge"], "required_fields": [{"field": ["schema"], "value": "p196.root.native_acceptance_cache_trace.original_full_acceptance.v1"}, {"field": ["status"], "value": "PASS_NATIVE_ACCEPTANCE_CACHE_TRACE_ORIGINAL_FULL_ACCEPTANCE"}, {"field": ["module"], "value": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace"}, {"field": ["source_commit"], "value": "df1f802cafc792b9c12addcc966fef9733f65478"}, {"field": ["source_tree"], "value": "7e22f986b29330cf0006d6f52477f05a2ccc4c9e"}, {"field": ["operations_commit"], "value": "912f2af9e668bf5ad09cecb4588eb1bb679ebe7e"}, {"field": ["source_API_commit"], "value": "adda1a787e395592cf0e5b3cc1e602d1b9cc7a91"}, {"field": ["run_id"], "value": 52030486156}, {"field": ["job_id"], "value": 160875492394}, {"field": ["attempt"], "value": 1}, {"field": ["source_sha256"], "value": "aa5bd3cb33f0d76e14697706fe5b1be9377ad5b063e15b23e34928fc36cd0964"}, {"field": ["source_git_blob"], "value": "93dbe7c5239e0651fb818ee9e87e5d7e4648dc53"}, {"field": ["source_bytes"], "value": 19540}, {"field": ["object_sha256"], "value": "542e5237d20a48346dce90cb31333c62d3d941a8e0c0fb787c6c154d8a9aa02d"}, {"field": ["object_git_blob"], "value": "6d0cfc8c016c76452e08848d71c8477ce109e7dd"}, {"field": ["object_bytes"], "value": 652088}, {"field": ["accepted_imports"], "value": 34}, {"field": ["total_closure"], "value": 35}, {"field": ["endpoint_count"], "value": 4}, {"field": ["actual_ordered_endpoint_count"], "value": 4}, {"field": ["endpoints"], "value": ["Agent104.DFASafety.NativeCNF.NativeAcceptanceCacheTrace.checked_acceptance_cache_call", "Agent104.DFASafety.NativeCNF.NativeAcceptanceCacheTrace.checked_edge_cache_call", "Agent104.DFASafety.NativeCNF.NativeAcceptanceCacheTrace.checked_cache_trace_exact", "Agent104.DFASafety.NativeCNF.NativeAcceptanceCacheTrace.checked_cache_trace_preserves_same_assignment"]}, {"field": ["ordered_axioms"], "value": {"Agent104.DFASafety.NativeCNF.NativeAcceptanceCacheTrace.checked_acceptance_cache_call": ["propext", "Quot.sound"], "Agent104.DFASafety.NativeCNF.NativeAcceptanceCacheTrace.checked_edge_cache_call": ["propext", "Quot.sound"], "Agent104.DFASafety.NativeCNF.NativeAcceptanceCacheTrace.checked_cache_trace_exact": ["propext", "Quot.sound"], "Agent104.DFASafety.NativeCNF.NativeAcceptanceCacheTrace.checked_cache_trace_preserves_same_assignment": ["propext", "Classical.choice", "Quot.sound"]}}, {"field": ["original_compile"], "value": {"Root_strict_adoption_commit": "45b84cff4c752498be5677efd46b444a6ba7d15f", "independent_strict_review_commit": "d60bda63487b2866c27c1b6c47d794eeac153216", "source_commit": "87e2833d0a81557dc7e7d28057f357cf683b5450", "run_id": 52021953476, "job_id": 160848130916, "attempt": 1, "compile_receipt": {"bytes": 40733, "sha256": "1366659fe02a6bea80d8735df55f1918197794c8ac6c9640078b2907f4225940", "git_blob": "41f3f7d2a01a63ce71234cac298e9d0ad52269b1"}, "compiled_report_sha256": "2875f0207bd45d278bd0659758c6ad83ac7ec087e94979a6582a9e40ee37e3ea", "original_log_requests": 1, "decoder_invocations": 1, "primary_invocations": 1, "closed": True, "adopted_primary_checks": 500, "adopted_independent_checks": 53, "prior_checks_replayed": 0}}, {"field": ["compile_receipt_sha256"], "value": "1366659fe02a6bea80d8735df55f1918197794c8ac6c9640078b2907f4225940"}, {"field": ["official_receipt_sha256"], "value": "4ce8fc690470b1d39b6b01e68eee50665e5d85f40ac63b0b486d4ab1f1519930"}, {"field": ["resources"], "value": {"official_timeout_per_step": 1200, "address_space_limit_bytes": 8589934592, "lean_threads": 1, "audit_stack_kib": 65536, "warning_as_error": True}}, {"field": ["original_log_requests"], "value": 1}, {"field": ["decoder_invocations"], "value": 1}, {"field": ["original_artifact_reads"], "value": 0}, {"field": ["original_intake_closed"], "value": True}, {"field": ["target_source_compiler_calls"], "value": 1}, {"field": ["official_replays"], "value": 1}, {"field": ["fresh_imported_axiom_audits"], "value": 1}, {"field": ["fresh_endpoint_audits"], "value": 4}, {"field": ["source_recompiles"], "value": 0}, {"field": ["old_import_compiles"], "value": 0}, {"field": ["old_proof_replays"], "value": 0}, {"field": ["all_protected_inputs_unchanged"], "value": True}, {"field": ["independent_review_commit"], "value": "50f2304db8e72d3ac2dc9257049a01bf6e8aab2d"}, {"field": ["independent_review_pin"], "value": {"bytes": 22311, "sha256": "61ccef084c341cf1d0e11fcb7fc9a75abd027bb7cdbb082168aa0a839d0485ab", "git_blob": "05cba56122b50f74ed63bab1699bc564cddc9b70"}}, {"field": ["independent_current_passes"], "value": 2274}, {"field": ["independent_current_failures"], "value": 0}, {"field": ["Root_checks_all_pass"], "value": True}, {"field": ["full_kernel_acceptance"], "value": True}, {"field": ["native_enablement"], "value": False}, {"field": ["P196"], "value": "UNRESOLVED"}], "historical_import_resources_preserved_exactly": True, "current_new_target_limits_remain": {"timeout_per_stage": 60, "address_space_limit_bytes": 8589934592, "lean_threads": 1, "stack_kib": 262144, "warning_as_error": True}}, {"path": "reference/native_finite_label_full_acceptance.json", "module": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement", "commit": "61dda8059fad0ee27dbf7172030ce4fcf97c2e1d", "bytes": 4920, "sha256": "12c22a664ebaf4697529d74bb749b45c842c943e826c9788467394d2ea2aa3fa", "git_blob": "5a1cf13c502a5eb92985fbc9edebc602b3134680", "genuine_full": True, "plan_sha_field": "native_finite_label_full_acceptance_sha256", "module_identity": {"source_sha256": "d4fc9273b4193451e5aa65655e07a505766e4288cfc525ad03a8689fcb548832", "source_bytes": 9623, "source_git_blob": "032ddde338027fcf11298b26cd98f67d0b8621d0", "object_sha256": "c1c7b52d841c0eca64b39875e9f77910dc03da4039c092bb672c84014bb6b999", "object_bytes": 268248, "object_git_blob": "18b8d6bdaf73c79f608e7f554760f8cda30d1ed6"}, "direct_p196_imports": ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport"], "required_fields": [{"field": ["schema"], "value": "p196.root.native_finite_label.original_full_acceptance.v1"}, {"field": ["status"], "value": "PASS_NATIVE_FINITE_LABEL_AGREEMENT_ORIGINAL_FULL_ACCEPTANCE"}, {"field": ["module"], "value": "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement"}, {"field": ["source_commit"], "value": "924f5532408bf8c7c7d7953c9e4628ccf7a4a053"}, {"field": ["run_id"], "value": 52024834390}, {"field": ["job_id"], "value": 160857319719}, {"field": ["attempt"], "value": 1}, {"field": ["source_sha256"], "value": "d4fc9273b4193451e5aa65655e07a505766e4288cfc525ad03a8689fcb548832"}, {"field": ["source_git_blob"], "value": "032ddde338027fcf11298b26cd98f67d0b8621d0"}, {"field": ["source_bytes"], "value": 9623}, {"field": ["object_sha256"], "value": "c1c7b52d841c0eca64b39875e9f77910dc03da4039c092bb672c84014bb6b999"}, {"field": ["object_git_blob"], "value": "18b8d6bdaf73c79f608e7f554760f8cda30d1ed6"}, {"field": ["object_bytes"], "value": 268248}, {"field": ["accepted_imports"], "value": 33}, {"field": ["total_closure"], "value": 34}, {"field": ["endpoint_count"], "value": 2}, {"field": ["endpoints"], "value": ["Agent104.DFASafety.NativeCNF.NativeFiniteLabelAgreement.checked_acceptance_label_agreement", "Agent104.DFASafety.NativeCNF.NativeFiniteLabelAgreement.checked_capture_preserves_same_assignment"]}, {"field": ["ordered_axioms"], "value": {"Agent104.DFASafety.NativeCNF.NativeFiniteLabelAgreement.checked_acceptance_label_agreement": ["propext", "Quot.sound"], "Agent104.DFASafety.NativeCNF.NativeFiniteLabelAgreement.checked_capture_preserves_same_assignment": ["propext", "Classical.choice", "Quot.sound"]}}, {"field": ["resources"], "value": {"compile_timeout_seconds": 60, "official_timeout_per_step": 60, "address_space_limit_bytes": 8589934592, "lean_threads": 1, "stack_kib": 262144, "warning_as_error": True}}, {"field": ["original_log_requests"], "value": 1}, {"field": ["decoder_invocations"], "value": 1}, {"field": ["original_artifact_reads"], "value": 0}, {"field": ["original_intake_closed"], "value": True}, {"field": ["target_source_compiler_calls"], "value": 1}, {"field": ["official_replays"], "value": 1}, {"field": ["fresh_imported_axiom_audits"], "value": 1}, {"field": ["fresh_endpoint_audits"], "value": 2}, {"field": ["source_recompiles"], "value": 0}, {"field": ["old_import_compiles"], "value": 0}, {"field": ["old_proof_replays"], "value": 0}, {"field": ["all_protected_inputs_unchanged"], "value": True}, {"field": ["full_kernel_acceptance"], "value": True}, {"field": ["native_enablement"], "value": False}, {"field": ["P196"], "value": "UNRESOLVED"}]}]
DIRECT = ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace", "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement"]
ENDPOINTS = ["Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_call_exact", "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_preserves_same_assignment", "Agent104.DFASafety.NativeCNF.NativeSampleUnitContinuation.checked_sample_trace_preserves_same_assignment"]
COUNTS = {"imports": 38, "closure": 39, "protected_paths": 117, "distinct_payloads": 115, "new_destinations": 6, "checkout_payloads": 85, "checkout_bytes": 9512217, "checkout_maximum": 3154488, "compile_protections": 118, "official_protections": 140}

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
         'All 38 current imports and both genuine direct FULL records required')
    donor_plan = pinned(package, DONOR['plan'])
    old_inventory = pinned(package, DONOR['inventory'])
    old_requirements = pinned(package, DONOR['requirements'])
    old_index = pinned(package, DONOR['checkout_index'])
    pinned(package, DONOR['source_manifest'])
    need(donor_plan['module'] == DONOR_MODULE and donor_plan['accepted_dependencies'] == 38 and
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
    need(api['status'] == 'PASS_NATIVE_SAMPLE_UNIT_CONTINUATION_SOURCE_API' and
         api['reviewed_commit'] == SOURCE_COMMIT and api['module'] == MODULE and
         api['source_sha256'] == SOURCE_PIN['sha256'] and api['source_bytes'] == SOURCE_PIN['bytes'] and
         api['source_git_blob'] == SOURCE_PIN['git_blob'] and
         api['endpoint_count'] == 3 and api['ordered_endpoints'] == ENDPOINTS == plan['endpoints'] and
         api['accepted_imports'] == 38 and api['complete_target_closure'] == 39 and
         api['all_dependencies_FULL'] is True and
         api['current_metadata_and_API_comparisons'] == 167 and api['current_failed_comparisons'] == 0 and
         api['all_checks_pass'] is True and api['reviewed_source_status'] == 'UNCOMPILED_SOURCE_ONLY' and
         api['source_compiler_calls'] == api['proof_calls'] == 0 and
         api['full_kernel_acceptance'] is False and api['execution_authorized'] is False,
         'Exact current three-endpoint source/API peer; no source proof replay')
    root_api = pinned(package, ROOT_API)
    need(root_api['status'] == 'PASS_ROOT_NATIVE_SAMPLE_UNIT_CONTINUATION_SOURCE_API' and
         root_api['source_commit'] == SOURCE_COMMIT and root_api['source'] == SOURCE_PIN and
         root_api['endpoints'] == ENDPOINTS and root_api['independent_review_commit'] == SOURCE_API_COMMIT and
         root_api['independent_review'] == {key:SOURCE_API[key] for key in ['bytes','sha256','git_blob']} and
         root_api['independent_review_paths'] == 46 and root_api['source_paths'] == 31 and
         root_api['accepted_imports'] == 38 and root_api['total_closure'] == 39 and
         root_api['independent_current_checks'] == 167 and root_api['Root_consumer_checks'] == 36 and
         root_api['all_pass'] is True and root_api['source_status'] == 'UNCOMPILED_SOURCE_ONLY' and
         root_api['source_compiler_calls'] == 0 and root_api['object'] is None and
         root_api['full_kernel_acceptance'] is False and
         plan['source_Root_API_adoption_sha256'] == ROOT_API['sha256'] and
         plan['source_API_Root_adoption']['commit'] == ROOT_API_COMMIT,
         'Exact Root source/API adoption; current activation remains independently gated')
    inventory = read(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    need(inventory['module'] == MODULE and inventory['direct_p196_imports'] == DIRECT and
         inventory['direct_standard_imports'] == [] and
         inventory['accepted_dependency_modules'] == inventory['required_dependency_modules'] == COUNTS['imports'] and
         inventory['pending_full_dependency_modules'] == 0 and
         inventory['prospective_total_module_closure'] == COUNTS['closure'],
         'Exact current 38-import inventory')
    by_name = {row['module']:row for row in inventory['modules']}
    old_by_name = {row['module']:row for row in old_inventory['modules']}
    need(len(by_name) == len(inventory['modules']) == 38 and len(old_by_name) == 38 and
         set(by_name) == set(old_by_name) and set(DIRECT) <= set(by_name) and
         all(by_name.get(name) == row for name,row in old_by_name.items()),
         'All 38 accepted donor rows retained exactly; no imported pair changed')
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
    need(accepted['schema'] == 'p196-native-sample-unit-continuation-accepted-imports-v1' and
         accepted['status'] == 'FROZEN_38_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS' and
         accepted['accepted_dependency_modules'] == accepted['required_dependency_modules'] == 38 and
         accepted['pending_full_dependency_modules'] == 0 and accepted['target_closure_modules'] == 39 and
         len(expected_imports) == 76 and accepted['protected_files'] == expected_imports,
         'Exactly 76 accepted source/object paths')
    requirements = read(package, 'requirements.json', plan['requirements_sha256'])
    additions = read(package, 'restoration_additions.json', plan['restoration_additions_sha256'])
    need(requirements['schema'] == 'p196-native-sample-unit-continuation-restoration-requirements-v1' and
         requirements['status'] == 'BOUND_EXACT_ACCEPTED_IMPORTS' and
         requirements['accepted_dependencies'] == requirements['required_dependencies'] == 38 and
         requirements['pending_full_dependencies'] == 0 and requirements['target_closure'] == 39 and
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
    need(inputs['schema'] == 'p196-native-sample-unit-continuation-execution-inputs-v1' and
         inputs['status'] == 'FROZEN_FULL_IMPORTS_AND_SAME_LABEL_SOURCE' and
         inputs['module'] == MODULE and inputs['source_sha256'] == SOURCE_PIN['sha256'] and
         inputs['source_bytes'] == SOURCE_PIN['bytes'] and inputs['dependency_count'] == 38 and
         inputs['complete_closure_count'] == 39 and inputs['protected_files'] == expected_files and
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
    return {'schema':'p196-native-sample-unit-continuation-actual-dependency-readback-v1',
            'status':'PASS_EXACT_ACCEPTED_NATIVE_LABEL_AND_CACHE_FULL_SAMPLE_UNIT_IMPORT_BINDING',
            'accepted_dependency_modules':38,'complete_target_closure':39,
            'protected_paths':COUNTS['protected_paths'],'distinct_payloads':COUNTS['distinct_payloads'],
            'accepted_module_pins':pins,'source_api_review_sha256':SOURCE_API['sha256'],
            'source_Root_API_adoption_sha256':ROOT_API['sha256'],
            'native_cache_trace_full_acceptance_sha256':plan['native_cache_trace_full_acceptance_sha256'],
            'native_finite_label_full_acceptance_sha256':plan['native_finite_label_full_acceptance_sha256'],
            'old_import_compiles':0,'old_proof_replays':0,'old_validator_invocations':0,
            'compiler_calls':0,'checker_calls':0,'restoration_calls':0,'native_enablement':False}
