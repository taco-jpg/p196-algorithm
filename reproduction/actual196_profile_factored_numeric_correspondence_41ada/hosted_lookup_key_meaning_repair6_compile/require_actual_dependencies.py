#!/usr/bin/env python3
"""Read only: require accepted Numeric and recovered ClauseSemantics before restoration."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f')
MODULE = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileFactoredNumericCorrespondence'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
BOUNDARY_SHA = '6ef580580ea61d0677bb57b0a847246a11ef9cd05cd0fa98c9779f5b0b62b22d'
INVENTORY_SHA = '0cfaaecdd695439aefdda4c8c559e448d9198aaa5f50d972c585788c055364ec'
BASE_REQUIREMENTS_SHA = 'df5e935d9d740e372632fbaf654363e4a101df366c8df115a8ae326e2e60773a'
IMPORT_PINS_SHA = 'f4d04b9a41f65ccde5af3508690548ee726b65c6146bdbc0c49f6ee3478c05f1'
SOURCE_REVIEW_SHA = 'c07fde0037c1955826acefd11b8a88142c02a8d92363bd0085578e0fe0afc143'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def need(value, message):
    if not value:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False)

def relative(name):
    path = Path(name)
    need(type(name) is str and not path.is_absolute() and path.parts and
         '..' not in path.parts and '\\' not in name and path.as_posix() == name,
         'Canonical package-relative evidence path')
    return path

def read(package, descriptor):
    need(type(descriptor) is dict and set(descriptor) in
         ({'path', 'sha256', 'bytes'}, {'path', 'sha256', 'bytes', 'git_blob'}) and
         type(descriptor['bytes']) is int and descriptor['bytes'] >= 0 and
         re.fullmatch('[0-9a-f]{64}', descriptor['sha256']) is not None,
         'Actual immutable evidence descriptor required')
    if 'git_blob' in descriptor:
        need(type(descriptor['git_blob']) is str and
             re.fullmatch('[0-9a-f]{40}', descriptor['git_blob']) is not None,
             'Exact optional Git blob identity required')
    path = package / relative(descriptor['path'])
    need(path.is_file() and not path.is_symlink(), 'Regular original evidence file')
    raw = path.read_bytes()
    need(len(raw) == descriptor['bytes'] and digest(raw) == descriptor['sha256'],
         'Exact original evidence bytes')
    if 'git_blob' in descriptor:
        framed = b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw
        need(hashlib.sha1(framed).hexdigest() == descriptor['git_blob'],
             'Exact original evidence Git blob')
    return raw

def pinned_json(package, name, sha):
    need(type(sha) is str and re.fullmatch('[0-9a-f]{64}', sha) is not None,
         'An actual evidence hash is required')
    path = package / relative(name)
    need(path.is_file() and not path.is_symlink(), 'Pinned JSON is a regular file')
    raw = path.read_bytes()
    need(digest(raw) == sha, 'Pinned JSON digest')
    return json.loads(raw)

def audit(raw, endpoints):
    text, position, observed = raw.decode('utf-8'), 0, {}
    pattern = re.compile(
        r"\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
    while position < len(text):
        match = pattern.match(text, position)
        need(match is not None, 'Unexpected original axiom-audit text')
        name, values = match.groups()
        axioms = [] if values is None else [v.strip() for v in values.split(',') if v.strip()]
        need(name not in observed and len(axioms) == len(set(axioms)) and
             set(axioms) <= ALLOWED_AXIOMS, 'Unique allowed endpoint axioms')
        observed[name] = axioms
        position = match.end()
    need(list(observed) == endpoints, 'Exact ordered original endpoint audit')
    return observed

def add_protected(destination, records):
    need(type(records) is dict, 'Original protected map required')
    for name, pin in records.items():
        need(type(name) is str and type(pin) is str and
             re.fullmatch('[0-9a-f]{64}', pin) is not None, 'Actual protected identity')
        path = Path(name)
        if not path.is_absolute():
            path = ROOT / relative(name)
        need(path.is_relative_to(ROOT) and '..' not in path.parts and
             '\\' not in name, 'Original protected workspace path')
        key = str(path)
        need(key not in destination or destination[key] == pin,
             'Conflicting original protected file')
        destination[key] = pin

def accepted_primary_view(group, original, acceptance, contract):
    """Read the exact Root-adopted Numeric schema; preserve both original records."""
    need(group == 'numeric' and original['schema'] == contract['primary_schema'] ==
         'p196-compact-numeric-original-full-result-v1' and
         original['status'] == contract['primary_status'] == 'PASS' and
         type(original['modules']) is list and len(original['modules']) == 1 and
         original['incomplete_modules'] == [] and
         acceptance['schema'] == 'p196-root-original-full-acceptance-v1' and
         acceptance['status'] == 'PASS_PROFILE_COMPACT_NUMERIC_CLAUSE_ORIGINAL_FULL_ACCEPTANCE' and
         acceptance['all_checks_pass'] is True and
         canonical(acceptance['module']) == canonical(original['modules'][0]) and
         acceptance['accepted_dependency_modules'] == 85 and acceptance['logical_module_count'] == 86 and
         acceptance['official_protected_entries'] == original['protected_file_count'] == 2272 and
         acceptance['source_recompiles'] == acceptance['accepted_import_replays'] ==
         acceptance['additional_compiler_calls'] == acceptance['additional_checker_calls'] ==
         acceptance['additional_proof_calls'] == 0,
         'Genuine original Numeric full acceptance and unchanged module record')
    need(original['original_official_run'] == acceptance['original_run_id'] == 51865313578 and
         original['original_official_job'] == acceptance['original_job_id'] == 160349547941 and
         original['source_commit'] == acceptance['original_source_commit'] ==
         '083a90daabd19a0142898227899d078bfd7e67e7' and
         original['original_official_attempt'] == acceptance['original_attempt'] == 1 and
         original['modules'][0]['first_official_replay'] is True and
         original['modules'][0]['prior_interrupted_official_attempts'] == 0,
         'Exact already completed original Numeric run, never a new replay')
    primary = dict(original)
    primary['incomplete_modules'] = 0
    return primary

def accepted_clause_semantics(package, descriptor, contract, pairs):
    need(set(descriptor) == {'source', 'object', 'trace', 'toolchain', 'accepted_objects',
                             'custody', 'published_acceptance', 'selector', 'verification'},
         'Complete exact published ClauseSemantics custody')
    raw = {key: read(package, value) for key, value in descriptor.items()}
    records = {key: json.loads(raw[key]) for key in
               ('accepted_objects', 'custody', 'published_acceptance', 'selector', 'verification')}
    objects, custody, published, selector, report = (
        records[key] for key in ('accepted_objects', 'custody', 'published_acceptance', 'selector', 'verification'))
    name = contract['module']
    need(name == 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseSemantics' and name not in pairs,
         'Only the recovered accepted ClauseSemantics module is added')
    need(objects['schema'] == 'p196-native-cnf-clause-accepted-objects-v1' and
         objects['source_commit'] == report['source_commit'] == contract['accepted_source_commit'] ==
         'ce36d081720e92d389cb1f49121bef011ff8c33f' and
         objects['report_sha256'] == digest(raw['verification']) == contract['report_sha256'] and
         objects['toolchain_sha256'] == digest(raw['toolchain']) and
         raw['toolchain'].strip() == b'leanprover/lean4:v4.19.0',
         'Exact accepted source, report and pinned Lean toolchain')
    rows = {row['module']: row for row in objects['modules']}
    need(len(rows) == len(objects['modules']) == 2 and name in rows,
         'Original two-module accepted-object record remains intact')
    row = rows[name]
    for role, file_name in (('source', 'source.lean'), ('object', 'module.olean'), ('trace', 'module.trace')):
        need(row['files'][file_name] == {'sha256': digest(raw[role]), 'bytes': len(raw[role])} and
             digest(raw[role]) == contract[role + '_sha256'] and len(raw[role]) == contract[role + '_bytes'],
             'Exact original ClauseSemantics ' + role)
    need(raw['object'].startswith(b'olean') and
         digest(raw['toolchain'].strip() + raw['object'] + raw['trace']) ==
         row['accepted_key'] == contract['accepted_module_key'] ==
         '4308f841d99bffb61877060f22f4bf95e3d36060f4451a769e4e523a8e82eccf',
         'Original accepted key from toolchain, object and trace bytes')
    need(selector['schema'] == 'p196-exact-published-acceptance-selector-v1' and
         selector['source_commit'] == contract['published_acceptance_commit'] ==
         '9efee64bcc5b7ff22183df860cf2d1847d2c70f4' and
         selector['source_path'] == 'docs/audit/lean_ci_verification.json' and
         selector['source_file']['sha256'] == digest(raw['published_acceptance']) and
         selector['source_file']['bytes'] == len(raw['published_acceptance']) and
         selector['selector'] == ['extensions', 11] and
         canonical(selector['value']) == canonical(published['extensions'][11]),
         'Exact selector in the retained repository acceptance record')
    extension = selector['value']
    need(extension['id'] == 'cnf' and
         extension['report']['sha256'] == digest(raw['verification']) and
         extension['report']['path'] == 'reports/research/NativeCNFClauseCompleteness/verification.json' and
         extension['ci']['source_commit'] == contract['accepted_source_commit'] and
         extension['ci']['conclusion'] == extension['ci']['job_conclusion'] == 'success' and
         extension['ci']['verifier_step_conclusion'] == extension['ci']['binder_step_conclusion'] == 'success' and
         extension['ci']['run_id'] == 51596903195 and extension['ci']['job_id'] == 159475769336 and
         extension['counts']['fresh_replays'] == 2 and extension['counts']['endpoint_entries'] == 26 and
         extension['artifact']['completion_marker_found'] is True,
         'Published genuine original full verification, no new proof')
    need(report['status'] == 'passed' and report['errors'] == [] and
         report['requested_build_modules'] ==
         ['P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules', name] and
         report['phases']['build']['status'] == report['phases']['axioms']['status'] ==
         report['phases']['kernel_replay']['status'] == report['phases']['rules']['status'] == 'passed' and
         report['phases']['build']['returncode'] == 0 and
         report['phases']['kernel_replay']['incomplete_count'] == 0 and
         report['phases']['kernel_replay']['accepted_module_keys'][name] == row['accepted_key'] and
         report['source_modules_sha256'][name] == contract['source_sha256'],
         'Accepted original kernel result binds this exact module')
    audited = report['endpoint_audits']['NativeCNFClauseCompleteness']
    need(len(contract['endpoints']) == contract['endpoint_count'] == 22 and
         audited['requested'][:22] == contract['endpoints'] and len(audited['requested']) == 26 and
         all(set(audited['observed_axioms'][endpoint]) <= ALLOWED_AXIOMS
             for endpoint in contract['endpoints']) and
         [line.split()[2] for line in raw['source'].decode('utf-8').splitlines()
          if line.startswith('#print axioms ')] == contract['short_endpoints'] and
         contract['endpoints'] == [contract['namespace'] + '.' + endpoint for endpoint in contract['short_endpoints']],
         'All original ClauseSemantics endpoints and allowed axioms are retained')
    prefix = 'accepted-vendor-objects/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClauseSemantics/'
    for role, file_name in (('source', 'source.lean'), ('object', 'module.olean'), ('trace', 'module.trace')):
        key = prefix + file_name
        need(extension['artifact']['member_sha256'][key] == digest(raw[role]) and
             custody['selected'][key]['sha256'] == digest(raw[role]) and
             custody['selected'][key]['bytes'] == len(raw[role]),
             'Original accepted member and later published-copy custody match')
    need(custody['schema'] == 'p196-published-clause-semantics-object-custody-v1' and
         custody['status'] == 'EXACT_ACCEPTED_PUBLISHED_OBJECT_RECOVERED' and
         custody['accepted_module'] == name and custody['read_commit'] == selector['source_commit'] and
         custody['recomputed_accepted_module_key'] == row['accepted_key'] and
         custody['published_zip']['sha256'] == extension['artifact']['sha256'] ==
         '6e75a4f95ae76039c5ba65ba1be7a3047082c8631d2a498d2bb0b7797b1d4e30' and
         custody['published_zip']['bytes'] == 1567596 and
         custody['published_copy_acquisitions'] == custody['archive_open_count'] == 1 and
         custody['selected_original_bodies_read'] == 5 and
         custody['original_provider_artifact_acquisitions'] == custody['original_logs_read'] ==
         custody['compile_calls'] == custody['proof_calls'] == custody['query_calls'] ==
         custody['runtime_restorations'] == 0,
         'Completed repository-copy custody is preserved without repetition')
    return {'source': contract['source_sha256'], 'object': contract['object_sha256']}

def require_original_failure(package, plan):
    previous_inputs = pinned_json(package, 'reference/original_first_compile_inputs.json',
                                  '4f85c725f49c6075a216697fe18bdc756890733e7acef040418ec16b79498feb')
    previous_requirements = pinned_json(package, 'reference/original_first_compile_requirements.json',
                                        'cdc8b9a3f476f2f36e6bada0b61f30c610d85d594cf4f5c91ee23b24075b727b')
    failure = pinned_json(package, 'original_failure/verification.json',
                          'a5c3d2c257078c9dbd75965098d7aaccf7d2482bdc5e4c1d2df94470049033e3')
    prior = pinned_json(package, 'original_failure/compile_receipt.json',
                        '292d60cd5a08dbe7e5b389f44d096b263a954fd305ead11cdc59fa22780cd90d')
    need(failure['schema'] == 'p196-factored-first-compile-original-failure-verification-v1' and
         failure['status'] == 'ORIGINAL_COMPILER_OUT_OF_MEMORY_NO_OBJECT' and
         failure['source_commit'] == 'a5decfda8c1583d42861b25874d7498425def640' and
         failure['run_id'] == 51874758817 and failure['job_id'] == 160379998899 and
         failure['run_attempt'] == 1 and failure['module'] == prior['module'] == MODULE,
         'Exact original failed provider identity and published custody')
    need(plan['original_failure_commit'] == '0a3716eba65a7a05aad0e7bf7b4eb217d234edd3' and
         plan['original_failed_source_sha256'] == failure['source_sha256'] ==
         prior['source_sha256'] == 'e663e5d58c4ae7e62a60e6616f95fe2232cb2d4dbbd3bd827ae55827146a16c3' and
         plan['source_sha256'] == '8a68c9020335beccba253c29927026ca4cc023efb0f93c80780a3bb015fd07bf' and
         plan['source_sha256'] != plan['original_failed_source_sha256'],
         'Only the separately reviewed changed source may be compiled')
    need(prior['schema'] == 'p196-owned-new-module-local-compile-v2' and
         prior['status'] == 'COMPILER_ERROR' and type(prior['returncode']) is int and
         prior['returncode'] == failure['returncode'] == 1 and
         prior['harness_sha256'] == 'f40f49eec60e7f291c5d51308a7d528adf1c2de68bbd71339bf66a5c9dab4f10' and
         prior['compiler_sha256'] == COMPILER and prior['timeout_seconds'] == 60 and
         prior['virtual_memory_limit_bytes'] == 8589934592 and
         prior['official_replay'] is False and prior['old_import_build'] is False and
         'object_sha256' not in prior and failure['actual_object'] is None and
         failure['actual_official_acceptance'] is None and
         failure['actual_compile_calls'] == 1 and
         failure['official_replays'] == failure['old_import_compiles'] == failure['old_proof_replays'] == 0,
         'Original OOM has no accepted target object or official replay')
    expected = {row['path']: row['sha256'] for row in previous_inputs['protected_files']}
    need(len(expected) == len(previous_inputs['protected_files']) == 2363 and
         {row['path']: row['sha256'] for row in previous_requirements['destinations']} == expected,
         'Complete original 2363 accepted inputs retained')
    target = ROOT / 'anchored_successor_normalization/native/lean' / Path(*MODULE.split('.')).with_suffix('.lean')
    expected[str(target)] = 'e663e5d58c4ae7e62a60e6616f95fe2232cb2d4dbbd3bd827ae55827146a16c3'
    need(len(expected) == 2364 and prior['protected_inputs_before'] == prior['protected_inputs_after'] == expected and
         prior['protected_inputs_unchanged'] is True and failure['protected_inputs_unchanged'] is True and
         failure['protected_paths'] == 2364, 'Original OOM left every source and input unchanged')
    need(set(plan['original_failure_files']) == {'verification', 'compile_receipt', 'compiler_log', 'source_snapshot'},
         'Four exact original failure bodies')
    log = read(package, plan['original_failure_files']['compiler_log'])
    snapshot = read(package, plan['original_failure_files']['source_snapshot'])
    need(log == b'INTERNAL PANIC: out of memory\n' and
         digest(log) == prior['compiler_log_sha256'] == failure['compiler_log']['sha256'] ==
         'cf6e327209e0b84b54d21e7f94dee3b0dbcb5dc178deaef11d95b6585d4c47e5' and
         len(snapshot) == 18475 and digest(snapshot) == 'e663e5d58c4ae7e62a60e6616f95fe2232cb2d4dbbd3bd827ae55827146a16c3',
         'Exact original panic and failed mathematical source bytes')
    for role in ('verification', 'compile_receipt'):
        read(package, plan['original_failure_files'][role])
    return previous_requirements, {
        str(ROOT / 'profile_factored_numeric_correspondence/resource_repair1_compile' / relative(row['path'])):
        row['sha256'] for row in plan['original_failure_files'].values()}

def require_previous_repair_failure(package, plan):
    previous_inputs = pinned_json(package, 'reference/previous_resource_repair_inputs.json',
                                  '061dc48e443936b9d81add45d17d261d0cfff2d3a0078a03a783c4807419be5e')
    previous_requirements = pinned_json(package, 'reference/previous_resource_repair_requirements.json',
                                        '26d1fa5d0592cb1483ce9b575b34586299f622376b7818e0b407271173b9b972')
    failure = pinned_json(package, 'previous_failure/verification.json',
                          '60a884eff3133d35fabd9dd63b9ef4cd95e2b7a7242270fc1495c15c6adb8183')
    prior = pinned_json(package, 'previous_failure/compile_receipt.json',
                        '15733ab3859e37367d02acf4235b857fb10a72f1ebaaec98f0801a37801c2e9b')
    need(failure['schema'] == 'p196-factored-resource-repair1-original-compile-failure-verification-v1' and
         failure['status'] == 'RESOURCE_REPAIR_COMPILE_TIMEOUT_WITH_ALLOCATION_FAILURE_NO_OBJECT' and
         failure['source_commit'] == '0a974d511d3ae9093137a68ad92d0a466399e0f1' and
         failure['run_id'] == 51878885792 and failure['job_id'] == 160393302498 and
         failure['attempt'] == 1 and failure['module'] == prior['module'] == MODULE,
         'Exact second failed source and original provider identity')
    need(plan['previous_failure_commit'] == '364a859d452e0f81fefd28df11b8a1622662bf3f' and
         plan['previous_failure_raw_commit'] == failure['raw_body_custody'] ==
         '580c5d840d47450c87415f75944d7c3d54b71205' and
         plan['previous_failed_source_sha256'] == failure['source']['sha256'] ==
         prior['source_sha256'] == '790d0c3345cf8457927f75212d95ec0b9f987439120f47b1af7429a8c5dc6e49' and
         plan['source_sha256'] != prior['source_sha256'] and plan['repair_index'] == 2,
         'Only the new second resource-repair source can proceed')
    need(prior['schema'] == 'p196-owned-new-module-local-compile-v2' and
         prior['status'] == failure['actual_compile_status'] == 'TIMEOUT' and
         prior['returncode'] is None and failure['returncode'] is None and
         prior['harness_sha256'] == '00a82cc1af9aef629df37a7111b159c33efa144c6f573057efd273170ccb2b4d' and
         prior['compiler_sha256'] == COMPILER and prior['timeout_seconds'] == 60 and
         prior['virtual_memory_limit_bytes'] == 8589934592 and
         '-j1' in prior['command'] and '-s262144' in prior['command'] and
         '-DwarningAsError=true' in prior['command'] and
         prior['official_replay'] is False and prior['old_import_build'] is False and
         'object_sha256' not in prior and failure['actual_object'] is None and
         failure['actual_compiled_only_report'] is None and
         failure['new_changed_source_compile_calls'] == 1 and failure['total_failed_source_versions'] == 2 and
         failure['old_source_reruns'] == failure['old_import_compiles'] ==
         failure['old_proof_replays'] == failure['official_replays'] == failure['fresh_imported_axiom_audits'] == 0 and
         failure['original_log_acquisitions'] == failure['original_decoder_invocations'] == 1 and
         failure['original_intake_closed'] is True and failure['same_source_automatic_retry_authorized'] is False,
         'Both failed versions stay historical with the original intake closed')
    expected = {row['path']: row['sha256'] for row in previous_inputs['protected_files']}
    need(len(expected) == len(previous_inputs['protected_files']) == 2368 and
         {row['path']: row['sha256'] for row in previous_requirements['destinations']} == expected,
         'All exact predecessor inputs retained')
    target = ROOT / 'anchored_successor_normalization/native/lean' / Path(*MODULE.split('.')).with_suffix('.lean')
    expected[str(target)] = plan['previous_failed_source_sha256']
    need(len(expected) == 2369 and prior['protected_inputs_before'] == prior['protected_inputs_after'] == expected and
         prior['protected_inputs_unchanged'] is True and failure['exact_before_after_protections'] is True and
         failure['complete_compile_protections'] == 2369,
         'All original second-failure inputs and source remain exact')
    need(set(plan['previous_failure_files']) == {'verification', 'compile_receipt', 'compiler_log', 'source_snapshot'},
         'Four exact second-failure bodies')
    log = read(package, plan['previous_failure_files']['compiler_log'])
    snapshot = read(package, plan['previous_failure_files']['source_snapshot'])
    need(log == b'libc++abi: terminating due to uncaught exception of type std::bad_alloc: std::bad_alloc\n' and
         digest(log) == prior['compiler_log_sha256'] == failure['compiler_log']['sha256'] ==
         '0476729d89ccebeaab38ba5a73e055ebae14b87efaff35f0e11421de282505b8' and
         len(snapshot) == 19315 and digest(snapshot) == plan['previous_failed_source_sha256'],
         'Exact retained allocation-failure text and old source')
    for role in ('verification', 'compile_receipt'):
        read(package, plan['previous_failure_files'][role])
    progress = json.loads(read(package, plan['declaration_progress_contract']))
    need(progress['source']['sha256'] == plan['source_sha256'] and progress['source']['bytes'] == 22414 and
         progress['maximum_calls'] == len(progress['markers']) == 24 and
         progress['maximum_raw_marker_bytes'] == 1062 and progress['mode'] == 'EXISTING_STDERR_STREAM' and
         progress['fixed_path'] is None and progress['actual_emission_observed'] is False and
         progress['compiler_calls'] == 0,
         'The source-only fixed marker contract carries no observed execution')
    protections = {str(ROOT / 'profile_factored_numeric_correspondence/resource_repair2_compile' /
                       relative(row['path'])): row['sha256'] for row in plan['previous_failure_files'].values()}
    protections[str(ROOT / 'profile_factored_numeric_correspondence/resource_repair2_compile/declaration_progress_contract.json')] = plan['declaration_progress_contract']['sha256']
    return previous_requirements, protections

def require_transport_failure(package, plan):
    contract = pinned_json(package, 'transport_failure_contract.json',
                           plan['transport_failure_contract_sha256'])
    failure = json.loads(read(package, contract['verification']))
    custody = json.loads(read(package, contract['custody']))
    binding = json.loads(read(package, contract['original_binding']))
    original = json.loads(read(package, contract['original_requirements']))
    original_inputs = json.loads(read(package, contract['original_inputs']))
    current = pinned_json(package, 'history/accepted_checkout_repair1_operations/requirements.json', plan['requirements_sha256'])
    need(contract['status'] == 'BOUND_PUBLISHED_HTTP403_FAILURE_CURRENT_SOURCE_NOT_COMPILED' and
         contract['module'] == MODULE and contract['source_sha256'] == plan['source_sha256'] and
         contract['source_bytes'] == plan['source_bytes'] == 22414 and
         contract['accepted_dependencies'] == 87 and contract['target_closure'] == 88 and
         contract['endpoint_count'] == 4 and
         contract['current_requirements_sha256'] == plan['requirements_sha256'] and
         contract['current_execution_inputs_sha256'] == plan['execution_inputs_sha256'],
         'Exact unchanged mathematical source and material transport-repair boundary')
    need(failure['schema'] == 'p196-factored-repair2-original-failure-verification-v1' and
         failure['status'] == 'HOSTED_PREFLIGHT_HTTP403_BEFORE_RESTORATION_OR_COMPILATION' and
         failure['source_commit'] == contract['original_activation'] ==
         '88d4725b12603fe0ea28bda395b04929cdeae244' and
         failure['run_id'] == contract['original_run_id'] == 51887352151 and
         failure['job_id'] == contract['original_job_id'] == 160420523859 and
         failure['attempt'] == contract['original_attempt'] == 1 and
         failure['mathematical_source_sha256'] == plan['source_sha256'] and
         failure['mathematical_source_bytes'] == 22414 and
         failure['restoration_started'] is False and failure['source_installation_started'] is False and
         failure['target_compiler_calls'] == failure['old_import_compiles'] == failure['official_replays'] == 0 and
         failure['actual_object'] is None and failure['actual_compile_receipt'] is None and
         failure['proof_acceptance'] is False,
         'The original HTTP403 attempt never reached this mathematical source')
    detail = failure['coordinator_failure']
    need(detail['phase'] == 'SOURCE_AND_DISPATCH_PREFLIGHT' and detail['error_class'] == 'HTTPError' and
         detail['http_status'] == 403 and detail['compile_helper_invocations'] == 0 and
         detail['no_automatic_retry'] is True and failure['no_automatic_retry'] is True,
         'Original preflight failure is closed, never silently retried')
    need(failure['original_log_acquisitions'] == custody['original_log_acquisitions'] ==
         contract['original_log_acquisitions'] == 1 and
         failure['original_decoder_invocations'] == custody['original_decoder_invocations'] ==
         contract['original_decoder_invocations'] == 1 and
         failure['original_intake_closed'] is custody['original_intake_closed'] is
         contract['original_intake_closed'] is True and
         custody['status'] == 'ORIGINAL_BYTES_PRESERVED_PROOF_NOT_ACCEPTED' and
         custody['source_commit'] == failure['source_commit'] and
         custody['run_id'] == failure['run_id'] and custody['job_id'] == failure['job_id'] and
         custody['attempt'] == 1 and custody['proof_acceptance'] is False and
         failure['original_artifact']['id'] == custody['artifact']['id'] ==
         contract['original_artifact_id'] == 17887813826 and
         failure['original_artifact']['reads'] == custody['artifact']['reads'] ==
         contract['original_artifact_reads'] == 0,
         'Published original custody, closed intake and unread artifact remain exact')
    need(binding['actual_source_commit'] == failure['source_commit'] and
         binding['actual_run_id'] == failure['run_id'] and
         binding['actual_job_id'] == failure['job_id'] and binding['actual_run_attempt'] == 1 and
         binding['actual_original_log_sha256'] == custody['log_sha256'] and
         binding['status'] == 'ACTUAL_ORIGINAL_LOG_BOUND_PENDING_SINGLE_DECODER' and
         binding['original_log_reads'] == 1 and binding['decoder_invocations'] == 0 and
         binding['artifact_downloads'] == binding['archive_scans'] == 0 and
         binding['proof_acceptance'] is False,
         'Historical pre-decode binding is preserved separately from later closed custody')
    need(original['required_paths'] == len(original['destinations']) ==
         len(original_inputs['protected_files']) == contract['original_protected_paths'] == 2374 and
         original['distinct_payloads'] == len(original['contents']) == contract['original_payloads'] == 1399 and
         {row['path']: row['sha256'] for row in original['destinations']} ==
         {row['path']: row['sha256'] for row in original_inputs['protected_files']} and
         all(row in current['destinations'] for row in original['destinations']) and
         all(canonical(current['contents'][key]) == canonical(value)
             for key, value in original['contents'].items()),
         'Every original protected row and content locator is unchanged')
    need(current['required_paths'] == contract['current_protected_paths'] == 2378 and
         current['distinct_payloads'] == contract['current_payloads'] == 1402 and
         len(contract['added_protections']) == 4,
         'Only the four explicit failure/source-review aliases are added')
    protected = {}
    for row in contract['added_protections']:
        read(package, row['package'])
        add_protected(protected, {row['destination']: row['package']['sha256']})
    need(len(protected) == 4, 'Four unique added protected paths')
    return protected

def require_material_source_repair(package, plan, historical_plan, requirements, inputs, inventory, contracts):
    contract = pinned_json(package, 'material_source_repair_contract.json',
                           plan['material_source_repair_contract_sha256'])
    need(contract['schema'] == 'p196-factored-material-lookup-key-meaning-repair-compile-binding-v1' and
         contract['status'] == 'BOUND_REVIEWED_NEW_MATHEMATICAL_SOURCE_OLD_INTAKES_CLOSED' and
         contract['module'] == plan['module'] == MODULE and contract['module_count'] == 1 and
         contract['endpoint_count'] == 4 and contract['endpoints'] == plan['endpoints'] and
         contract['source_commit'] == plan['compile_preparation_commit'] ==
         'e0cf3cfa0209f08182ff85988dc596d33fc457fe' and
         contract['source']['sha256'] == plan['source_sha256'] ==
         '252b86c23759212c343112569307aade5e4d6fd9c71a9a3c0efe20c019af1218' and
         contract['source']['bytes'] == plan['source_bytes'] == 22687 and
         contract['repair_index'] == plan['repair_index'] == 3 and contract['lookup_key_meaning_repair_index'] == 1,
         'Only the independently reviewed material mathematical repair is current')
    review = json.loads(read(package, contract['source_API']))
    request = json.loads(read(package, contract['source_review_request']))
    need(contract['required_source_API_fields'] == request['required_review_fields'] and
         len(contract['required_source_API_fields']) == 62,
         'All exact source API consumer fields are retained')
    for key, value in contract['required_source_API_fields'].items():
        need(key in review and canonical(review[key]) == canonical(value), 'Current source API field: ' + key)
    need(review['reviewed_commit'] == contract['source_commit'] and
         contract['source_API_commit'] == '7caee7c40d45fb70f86dc345a543e114cb0fa39e' and
         contract['source_API']['sha256'] == plan['source_api_review_sha256'] ==
         contracts['source_API_review']['sha256'], 'Exact current independent source API identity')
    adoption = json.loads(read(package, contract['root_source_adoption']))
    need(adoption['status'] == 'ACCEPTED_SOURCE_API_ONLY_FIRST_NEW_COMPILATION_PENDING' and
         adoption['source_preparation_commit'] == contract['source_commit'] and
         adoption['source']['sha'] == plan['source_sha256'] and adoption['source']['bytes'] == 22687 and
         adoption['independent_commit'] == contract['source_API_commit'] and
         adoption['independent_review']['sha'] == contract['source_API']['sha256'] and
         adoption['accepted_imports'] == 87 and adoption['target_closure'] == 88 and
         adoption['ordered_endpoints'] == plan['endpoints'] and
         adoption['new_source_compiler_calls'] == adoption['accepted_import_compiles'] ==
         adoption['old_proof_replays'] == adoption['official_replays'] == adoption['original_reads'] == 0 and
         adoption['full_kernel_acceptance'] is False and adoption['resource_improvement_observed'] is False,
         'Root adopted source only; no compilation or resource outcome is inferred')
    record = json.loads(read(package, contract['source_record']))
    source_inventory = json.loads(read(package, contract['source_inventory']))
    source = read(package, {'path': 'compile_source/ProfileFactoredNumericCorrespondence.lean.txt',
                           'sha256': plan['source_sha256'], 'bytes': 22687})
    need(record['source']['sha256'] == source_inventory['source_sha256'] == digest(source) and
         source_inventory['source_bytes'] == 22687 and source_inventory['accepted_dependency_modules'] == 87 and
         source_inventory['prospective_total_module_closure'] == 88 and
         canonical(source_inventory['modules']) == canonical(inventory['modules']) and
         record['four_endpoint_statements_byte_identical'] is True and
         record['all_existing_definitions_byte_identical'] is True and record['original_87_import_rows_exact'] is True and
         record['entire_source_from_marker04_byte_identical'] is True and
         record['same_M_rc_z_last_ids_assignment_retained'] is True and
         record['actual_numeric_interpretation_remains_required'] is True and
         record['resource_improvement_observed'] is False and record['source_elaboration_observed'] is False,
         'Exact current source and imports retain their precise conditional theorem scope')
    progress = json.loads(read(package, contract['progress']))
    need(progress['source']['sha256'] == plan['source_sha256'] and progress['source']['bytes'] == 22687 and
         progress['maximum_calls'] == len(progress['markers']) == 24 and progress['maximum_raw_marker_bytes'] == 1062 and
         progress['mode'] == 'EXISTING_STDERR_STREAM' and progress['fixed_path'] is None and
         progress['actual_emission_observed'] is False and progress['compiler_calls'] == 0,
         'All new-source fixed progress markers remain unobserved')
    limits = {'wall_seconds': 60, 'address_space_bytes': 8589934592, 'jobs': 1, 'stack_kib': 262144,
              'max_rec_depth': 10000, 'max_heartbeats': 4000000, 'warning_as_error': True, 'limits_increased': False}
    constraints = json.loads(read(package, contract['Root_constraints']))
    need(canonical(contract['limits']) == canonical(review['limits']) == canonical(adoption['limits']) ==
         canonical(record['resource_limits']) == canonical(constraints['limits']) == canonical(limits) and
         constraints['mathematical_source_commit'] == contract['source_commit'] and
         constraints['source_API_peer_commit'] == contract['source_API_commit'] and
         constraints['new_target_compiler_limit'] == contract['new_target_compiler_limit'] == 1 and
         constraints['original_failure_compiler_calls_total'] == contract['original_failed_target_compiler_calls'] == 3 and
         constraints['prior_HTTP403_compiler_calls'] == contract['original_transport_failure_compiler_calls'] == 0 and
         constraints['old_failed_source_retry'] is False and constraints['accepted_import_recompile'] is False and
         constraints['accepted_proof_replay'] is False and constraints['original_intakes_closed'] is True,
         'Unchanged strict resources, one new call and permanently closed historical attempts')
    old_requirements = json.loads(read(package, contract['previous_checkout_requirements']))
    old_inputs = json.loads(read(package, contract['previous_checkout_inputs']))
    need(historical_plan == json.loads(read(package, contract['previous_checkout_plan'])) and
         historical_plan['source_sha256'] == contract['previous_source_sha256'] ==
         '8a68c9020335beccba253c29927026ca4cc023efb0f93c80780a3bb015fd07bf' and
         old_requirements['required_paths'] == len(old_requirements['destinations']) ==
         len(old_inputs['protected_files']) == contract['previous_protected_paths'] == 2378 and
         old_requirements['distinct_payloads'] == len(old_requirements['contents']) ==
         contract['previous_payload_locators'] == 1402 and
         all(row in requirements['destinations'] for row in old_requirements['destinations']) and
         all(canonical(requirements['contents'][key]) == canonical(value)
             for key, value in old_requirements['contents'].items()),
         'All previous 2378 destination descriptors and 1402 content locators remain exact')
    old_map = {row['path']: row['sha256'] for row in old_inputs['protected_files']}
    need(len(old_map) == 2378 and old_map == {row['path']: row['sha256'] for row in old_requirements['destinations']},
         'The old restoration and compiler input maps agree')
    prior = json.loads(read(package, contract['original_failure_receipt']))
    failure = json.loads(read(package, contract['original_failure_verification']))
    custody = json.loads(read(package, contract['original_failure_custody']))
    log = read(package, contract['original_failure_log'])
    snapshot = read(package, contract['original_failure_source'])
    expected = dict(old_map)
    target = ROOT / 'anchored_successor_normalization/native/lean' / Path(*MODULE.split('.')).with_suffix('.lean')
    expected[str(target)] = contract['previous_source_sha256']
    need(prior['schema'] == 'p196-owned-new-module-local-compile-v2' and prior['module'] == failure['module'] == MODULE and
         prior['status'] == failure['compile_status'] == contract['original_failure_status'] == 'TIMEOUT' and
         prior['returncode'] is failure['returncode'] is None and
         prior['source_sha256'] == failure['source_sha256'] == contract['previous_source_sha256'] and
         prior['compiler_sha256'] == COMPILER and prior['harness_sha256'] == historical_plan['harness_sha256'] and
         prior['command'] == contract['original_command'] and prior['timeout_seconds'] == 60 and
         prior['virtual_memory_limit_bytes'] == 8589934592 and
         prior['protected_inputs_before'] == prior['protected_inputs_after'] == expected and
         len(expected) == contract['previous_compile_protections'] == 2379 and prior['protected_inputs_unchanged'] is True and
         prior['official_replay'] is False and prior['old_import_build'] is False and
         'object_sha256' not in prior and 'object_bytes' not in prior,
         'One genuine strict failure on the old source, with no object')
    need(failure['status'] == 'VERIFIED_ORIGINAL_COMPILER_TIMEOUT_WITH_BAD_ALLOC_DIAGNOSTIC' and
         failure['source_commit'] == custody['source_commit'] == contract['original_source_commit'] ==
         'ccd6336d3aeb240628bbe9edb7f3fea645843108' and
         failure['run_id'] == custody['run_id'] == contract['original_run_id'] == 51970067249 and
         failure['job_id'] == custody['job_id'] == contract['original_job_id'] == 160682694701 and
         failure['attempt'] == custody['attempt'] == contract['original_attempt'] == 1 and
         failure['compile_receipt_sha256'] == contract['original_failure_receipt']['sha256'] and
         failure['compiler_log_sha256'] == prior['compiler_log_sha256'] == digest(log) and
         digest(snapshot) == contract['previous_source_sha256'] and len(snapshot) == 22414 and
         log == b'P196_FACTORED_DECL 00_before_Key\nP196_FACTORED_DECL 01_before_lookupKey\nP196_FACTORED_DECL 02_before_Meaning\nP196_FACTORED_DECL 03_before_lookup_key_meaning\nlibc++abi: terminating due to uncaught exception of type std::bad_alloc: std::bad_alloc\n' and
         failure['input_paths'] == 2378 and failure['protections'] == 2379 and failure['all_inputs_unchanged'] is True and
         failure['object_exported'] is False and failure['compiled_report_exported'] is False and
         failure['accepted_endpoints'] == 0 and failure['full_kernel_acceptance'] is False and
         failure['original_retry_permitted'] is False,
         'Exact original failure text and declaration interval; internal cause remains unproven')
    intake = custody['original_intake']
    need(failure['original_log_requests'] == intake['original_log_requests'] == 1 and
         failure['decoder_invocations'] == intake['decoder_invocations'] == 1 and
         failure['original_intake_closed'] is intake['original_intake_closed'] is True and
         failure['original_artifact_reads'] == intake['original_artifact_reads'] == 0 and
         intake['artifact']['id'] == contract['original_artifact_id'] == 17921045949 and
         intake['artifact']['read'] is False and custody['original_archive_read'] is False and
         custody['proof_acceptance'] is False and custody['new_object_exported'] is False and
         custody['compiled_only_report_exported'] is False and
         contract['current_source_compiler_calls'] == contract['accepted_import_compiles'] ==
         contract['accepted_import_replays'] == contract['original_retries'] == 0 and
         contract['actual_compile'] is contract['actual_object'] is contract['actual_official_acceptance'] is None,
         'Old original intake stays closed and the materially new target has not run')
    need(contract['current_requirements_sha256'] == plan['requirements_sha256'] and
         contract['current_execution_inputs_sha256'] == plan['execution_inputs_sha256'] and
         contract['protected_paths'] == requirements['required_paths'] == len(inputs['protected_files']) == 2398 and
         contract['payload_locators'] == len(requirements['contents']) == 1422 and
         contract['prospective_compile_protections'] == 2399 and len(contract['added_protections']) == 20,
         'Exactly twenty new source and failed-compile evidence aliases are appended')
    additions = {}
    for row in contract['added_protections']:
        read(package, row['package'])
        add_protected(additions, {row['destination']: row['package']['sha256']})
    need(len(additions) == 20 and not set(additions).intersection(old_map), 'No historical path is overwritten')
    for descriptor in (contract['source_derivation'], contract['source_preparation_manifest'],
                       contract['previous_checkout_contracts'], contract['previous_checkout_source_peer']):
        read(package, descriptor)
    return additions

def require_previous_dependencies(package, plan):
    historical_plan = pinned_json(package, 'history/accepted_checkout_repair1_operations/plan.json',
                                  'cbf17a512283e636e0c421acf0aa9c8d945940f3f7013d58cdd00b5c0d29c0f1')
    historical_contracts = pinned_json(package, 'history/accepted_checkout_repair1_operations/acceptance_contracts.json',
                                       'c925ecf68c4f5d4f5c6c246b6a54e3f34f26dd597c2226175e51329bbd8913ff')
    transport_failure_protections = require_transport_failure(package, historical_plan)
    previous_requirements, failure_protections = require_original_failure(package, historical_plan)
    previous_repair_requirements, repair_failure_protections = require_previous_repair_failure(package, historical_plan)
    boundary = pinned_json(package, 'reference/original_source_record.json', BOUNDARY_SHA)
    original = pinned_json(package, 'reference/accepted_numeric_import_inventory.json', INVENTORY_SHA)
    source_inventory = pinned_json(package, 'reference/recovered_dependency_inventory.json', IMPORT_PINS_SHA)
    base = pinned_json(package, 'reference/accepted_numeric_first_official_requirements.json', BASE_REQUIREMENTS_SHA)
    source_review = pinned_json(package, 'reference/original_source_API_review.json', SOURCE_REVIEW_SHA)
    repair_review = pinned_json(package, 'compile_source/independent_source_API_review.json', historical_plan['source_api_review_sha256'])
    repair = pinned_json(package, 'reference/resource_repair_source_record.json', plan['resource_repair_record_sha256'])
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    direct = ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause',
              'P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseSemantics']
    need(source_inventory['schema'] == 'p196-profile-factored-numeric-correspondence-source-dependencies-v1' and
         source_inventory['status'] == 'ALL_87_ACCEPTED_DEPENDENCY_OBJECT_IDENTITIES_BOUND_TARGET_UNCOMPILED' and
         source_inventory['target_module'] == MODULE and
         source_inventory['source_sha256'] == plan['original_failed_source_sha256'] and source_inventory['source_bytes'] == 18475 and
         type(source_inventory['accepted_dependency_modules']) is int and
         source_inventory['accepted_dependency_modules'] == 87 and
         type(source_inventory['prospective_total_module_closure']) is int and
         source_inventory['prospective_total_module_closure'] == 88 and
         source_inventory['direct_p196_imports'] == direct and
         source_inventory['original_85_rows_unchanged'] is True and
         source_inventory['all_actual_object_carriers_bound'] is True and
         source_inventory['missing_original_object_carriers'] == [] and
         source_inventory['target_compile_calls'] == source_inventory['old_proof_replays'] == 0,
         'All 87 original accepted dependency identities are now bound')
    source_pins = source_inventory['modules']
    need(binding['status'] == contracts['status'] == 'BOUND_ACTUAL_NUMERIC_AND_CLAUSE_SEMANTICS_ACCEPTANCE' and
         binding['module'] == contracts['module'] == MODULE and
         type(binding['dependency_count']) is int and binding['dependency_count'] == 87 and
         type(binding['complete_closure_count']) is int and binding['complete_closure_count'] == 88 and
         set(binding['groups']) == set(contracts['groups']) == {'numeric'} and
         contracts['currently_accepted_dependencies'] == 87 and contracts['pending_dependencies'] == 0,
         'Only actual Numeric full acceptance and recovered ClauseSemantics are bound')
    need(boundary['schema'] == 'p196-profile-factored-numeric-correspondence-source-v1' and
         boundary['status'] == 'UNCOMPILED_SOURCE_REVIEW_REQUESTED' and boundary['module'] == MODULE and
         boundary['accepted_dependency_modules'] == 87 and boundary['prospective_total_module_closure'] == 88 and
         boundary['source']['sha256'] == plan['original_failed_source_sha256'] and
         boundary['source']['bytes'] == 18475 and
         boundary['endpoint_count'] == 4 and boundary['endpoints'] == plan['endpoints'] and
         boundary['original_object_carrier_missing'] == [direct[1]],
         'Reviewed four-endpoint source and original missing-carrier history stay exact')
    need(source_review['status'] == 'PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_SOURCE_API' and
         source_review['reviewed_commit'] == contracts['original_source_boundary_commit'] ==
         'e8ad66480ae62aa6d93594e467c389e1e279b889' and
         source_review['source_sha256'] == plan['original_failed_source_sha256'] and source_review['source_bytes'] == 18475 and
         source_review['intended_source_bound_import_modules'] == 87 and
         source_review['prospective_target_closure'] == 88 and
         source_review['endpoint_count'] == 4 and source_review['endpoints'] == plan['endpoints'] and
         source_review['source_only'] is True and source_review['execution_authorized'] is False and
         source_review['target_elaboration_verified'] is False and
         source_review['target_compiler_calls'] == source_review['checker_calls'] ==
         source_review['old_proof_replays'] == source_review['native_queries'] == 0 and
         source_review['target_compile_receipt'] is None and source_review['target_object'] is None and
         source_review['all_actual_object_carriers_bound'] is False and
         source_review['missing_original_object_carriers'] == [direct[1]] and
         contracts['original_source_API_review']['sha256'] == SOURCE_REVIEW_SHA and
         contracts['original_missing_carrier_history_preserved'] is True and
         contracts['actual_carrier_now_bound'] is True,
         'Independent source verdict is unchanged; later genuine custody closes its original missing slot')
    need(repair['schema'] == 'p196-profile-factored-numeric-correspondence-proof-resource-repair2-source-v1' and
         repair['status'] == 'UNCOMPILED_SOURCE_REVIEW_REQUESTED' and repair['module'] == MODULE and
         repair['source']['sha256'] == historical_contracts['source_sha256'] == historical_plan['source_sha256'] and
         repair['source']['bytes'] == historical_contracts['source_bytes'] == historical_plan['source_bytes'] == 22414 and
         repair['previous_source']['sha256'] == historical_plan['previous_failed_source_sha256'] and
         repair['original_failure_commit'] == historical_plan['previous_failure_raw_commit'] and
         repair['accepted_dependency_modules'] == 87 and repair['prospective_total_module_closure'] == 88 and
         repair['endpoint_count'] == 4 and repair['endpoints'] == historical_plan['endpoints'] and
         repair['all_endpoint_statements_unchanged'] is True and repair['mathematical_definitions_unchanged'] is True and
         repair['same_witness_preserved'] is True and repair['source_resource_limits_unchanged'] is True and
         repair['actual_numeric_interpretation_remains_required'] is True and
         repair['progress_markers'] == 24 and repair['maximum_progress_raw_bytes'] == 1062 and
         repair['additional_diagnostic_option']['stderrAsMessages'] is False and
         repair['original_intake_closed'] is True and
         repair['target_compiler_calls'] == repair['old_source_reruns'] == repair['old_proof_replays'] == 0,
         'Exact second resource-only source successor and bounded fixed diagnostics')
    need(repair_review['status'] == 'PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_RESOURCE_REPAIR_SOURCE_API' and
         repair_review['repair_index'] == 2 and repair_review['reviewed_commit'] ==
         historical_contracts['source_boundary_commit'] == 'fe5e1cc403ff9be66eab83b5e9c81eb3c647241f' and
         repair_review['source_git_blob'] == 'afac49914e982bd8989822b7dea983940b8fc2fe' and
         repair_review['source_sha256'] == historical_plan['source_sha256'] and repair_review['source_bytes'] == 22414 and
         repair_review['original_source_sha256'] == historical_plan['previous_failed_source_sha256'] and
         repair_review['dependency_inventory_sha256'] == '9208988e9290845aae58187cb1f6a5047e03fdaf74a23a95f1a9b23df1284b3e' and
         repair_review['source_derivation_sha256'] == 'ecdb4ccf0efd7f578f704dda681db25e3186959005404eadfa2cf55546fa634f' and
         repair_review['declaration_progress_contract_sha256'] == historical_plan['declaration_progress_contract']['sha256'] and
         repair_review['original_failure_receipt_sha256'] == historical_plan['previous_compile_receipt_sha256'] and
         repair_review['original_failure_log_sha256'] == historical_plan['previous_compiler_log_sha256'] and
         repair_review['endpoint_count'] == 4 and repair_review['accepted_dependencies'] == 87 and
         repair_review['target_closure'] == 88 and repair_review['source_only'] is True and
         repair_review['all_endpoint_statements_unchanged'] is True and
         repair_review['mathematical_definitions_unchanged'] is True and repair_review['same_witness_preserved'] is True and
         repair_review['resource_limits_unchanged'] is True and repair_review['resource_behavior'] == 'UNOBSERVED' and
         repair_review['target_elaboration_verified'] is False and repair_review['execution_authorized'] is False and
         repair_review['target_compiler_calls'] == repair_review['old_proof_replays'] == repair_review['original_intake_calls'] == 0 and
         historical_contracts['source_API_review']['sha256'] == historical_plan['source_api_review_sha256'],
         'Independent second resource-repair source/API review with no measured outcome')
    need(original['status'] == 'BOUND_ACTUAL_ACCEPTED_DEPENDENCIES' and
         original['module'] == contracts['groups']['numeric']['module'] and
         original['source_sha256'] == contracts['groups']['numeric']['source_sha256'] and
         original['source_bytes'] == 12883 and original['accepted_dependency_modules'] == 85 and
         original['prospective_total_module_closure'] == 86 and
         type(source_pins) is list and len(source_pins) == 87,
         'Exact accepted Numeric parent inventory and completed 87-pair source boundary')
    reviewed_pairs = {row['module']: {'source': row['source_sha256'], 'object': row['object_sha256']}
                      for row in source_pins}
    need(len(reviewed_pairs) == 87, 'Unique reviewed source-pair inventory')
    need(inventory['status'] == 'BOUND_ACTUAL_ACCEPTED_DEPENDENCIES' and
         inventory['module'] == MODULE and inventory['source_sha256'] == plan['source_sha256'] and
         inventory['source_bytes'] == 22687 and
         inventory['direct_p196_imports'] == inventory['direct_imports'] == direct and
         type(inventory['accepted_dependency_modules']) is int and inventory['accepted_dependency_modules'] == 87 and
         type(inventory['prospective_total_module_closure']) is int and inventory['prospective_total_module_closure'] == 88 and
         inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Only accepted Numeric and recovered ClauseSemantics extend the original 85-module graph')
    pairs, protected = {}, {}
    for group in ('numeric',):
        desc, contract = binding['groups'][group], contracts['groups'][group]
        need(set(desc) == {'primary', 'official', 'invocation', 'compile', 'compiler_log',
                           'kernel_log', 'audit_log', 'audit_query', 'independent_review'},
             'Complete original proof evidence')
        raw = {key: read(package, value) for key, value in desc.items()}
        primary, official, invocation, compile_receipt = (
            json.loads(raw[key]) for key in ('primary', 'official', 'invocation', 'compile'))
        acceptance = json.loads(raw['independent_review'])
        primary = accepted_primary_view(group, primary, acceptance, contract)
        acceptance = {**acceptance, **acceptance['module']}
        need(type(contract['primary_sha256']) is str and
             re.fullmatch('[0-9a-f]{64}', contract['primary_sha256']) is not None and
             desc['primary']['sha256'] == contract['primary_sha256'] and
             desc['independent_review']['sha256'] == contract['independent_review_sha256'] and
             type(acceptance['status']) is str and acceptance['status'].startswith('PASS_') and
             acceptance['primary_sha256'] == contract['primary_sha256'] and
             acceptance['source_sha256'] == contract['source_sha256'] and
             acceptance['object_sha256'] == contract['object_sha256'] and
             acceptance['official_receipt_sha256'] == desc['official']['sha256'] and
             acceptance['invocation_receipt_sha256'] == desc['invocation']['sha256'],
             'Exact independent original acceptance and primary identity')
        if contract['primary_sha256'] is not None:
            need(desc['primary']['sha256'] == contract['primary_sha256'], 'Existing accepted primary remains exact')
        if contract['compile_receipt_sha256'] is not None:
            need(desc['compile']['sha256'] == contract['compile_receipt_sha256'], 'Original successful compile receipt remains exact')
        for key, expected in (('module_count', 1), ('fresh_kernel_replays', 1),
                              ('fresh_endpoint_audits', len(contract['endpoints'])),
                              ('incomplete_modules', 0),
                              ('accepted_dependency_modules', contract['accepted_dependencies']),
                              ('accepted_dependency_compiles', 0), ('accepted_dependency_replays', 0),
                              ('source_recompiles_during_official_gate', 0)):
            need(type(primary[key]) is int and primary[key] == expected, 'Actual accepted count: ' + key)
        need(primary['status'] == 'PASS' and primary['compiler_sha256'] == COMPILER and
             primary['checker_sha256'] == CHECKER and primary['helper_sha256'] == HELPER and
             len(primary['modules']) == 1, 'Actual accepted tools and one target')
        row = primary['modules'][0]
        need(row['module'] == contract['module'] and row['source_sha256'] == contract['source_sha256'] and
             row['endpoints'] == contract['endpoints'] and
             re.fullmatch('[0-9a-f]{64}', row['object_sha256']) is not None and
             type(row['object_bytes']) is int and row['object_bytes'] >= 64,
             'Actual target source, object and ordered endpoints')
        if contract['object_sha256'] is not None:
            need(row['object_sha256'] == contract['object_sha256'] and
                 row['object_bytes'] == contract['object_bytes'], 'Existing genuine compiled object preserved')
        expected_closure = dict(primary['accepted_module_pins'])
        need(len(expected_closure) == contract['accepted_dependencies'] and
             row['module'] not in expected_closure, 'Accepted imports exclude the new target')
        expected_closure[row['module']] = {'source': row['source_sha256'], 'object': row['object_sha256']}
        need(official['status'] == invocation['status'] == 'PASS' and
             official['module'] == invocation['module'] == row['module'] and
             canonical(official['before']) == canonical(official['after']) == canonical(expected_closure) ==
             canonical(invocation['expected_closure']) and
             canonical(invocation['protected_before']) == canonical(invocation['protected_after']),
             'Original same-object replay and unchanged complete closure')
        need(official['source_recompile'] is False and invocation['source_recompile'] is False and
             type(invocation['accepted_import_replays']) is int and invocation['accepted_import_replays'] == 0 and
             type(invocation['official_replays']) is int and invocation['official_replays'] == 1 and
             type(invocation['fresh_endpoint_audits']) is int and
             invocation['fresh_endpoint_audits'] == len(contract['endpoints']) and
             official['address_space_limit_bytes'] == 8 * 1024**3 and
             official['timeout_per_step'] == 1200 and official['endpoints'] == contract['endpoints'] and
             invocation['official_receipt_sha256'] == row['official_receipt_sha256'] == desc['official']['sha256'] and
             row['invocation_receipt_sha256'] == desc['invocation']['sha256'] and
             primary['plan_sha256'] == invocation['plan_sha256'] == contract['plan_sha256'] and
             primary['wrapper_sha256'] == invocation['wrapper_sha256'] == contract['wrapper_sha256'] and
             invocation['helper_sha256'] == HELPER, 'Exact original official receipt chain')
        steps = official['steps']
        need([step['stage'] for step in steps] == ['official_kernel_replay', 'imported_axiom_audit'] and
             all(type(step['returncode']) is int and step['returncode'] == 0 for step in steps) and
             steps[0]['log_sha256'] == digest(raw['kernel_log']) and
             steps[1]['log_sha256'] == digest(raw['audit_log']), 'Both completed original stages')
        need(raw['kernel_log'].decode('utf-8').strip() == 'replaying ' + row['module'] and
             raw['audit_query'].decode('utf-8') == 'import ' + row['module'] + '\n' +
                 '\n'.join('#print axioms ' + e for e in contract['endpoints']) + '\n',
             'Exact original target and imported audit query')
        audited = audit(raw['audit_log'], contract['endpoints'])
        need(canonical(audited) == canonical(row['ordered_axiom_audit']) ==
             canonical(invocation['ordered_axiom_audit']), 'Original ordered allowed-axiom records')
        need(compile_receipt['status'] == 'COMPILER_SUCCESS' and
             type(compile_receipt['returncode']) is int and compile_receipt['returncode'] == 0 and
             compile_receipt['module'] == row['module'] and
             compile_receipt['source_sha256'] == row['source_sha256'] and
             compile_receipt['object_sha256'] == row['object_sha256'] and
             type(compile_receipt['object_bytes']) is int and compile_receipt['object_bytes'] == row['object_bytes'] and
             compile_receipt['virtual_memory_limit_bytes'] == 8 * 1024**3 and
             type(compile_receipt['timeout_seconds']) is int and 1 <= compile_receipt['timeout_seconds'] <= 1200 and
             compile_receipt['compiler_sha256'] == COMPILER and
             compile_receipt['compiler_log_sha256'] == digest(raw['compiler_log']) and
             row['compile_receipt_sha256'] == desc['compile']['sha256'] and
             compile_receipt['official_replay'] is False and compile_receipt['old_import_build'] is False and
             compile_receipt['protected_inputs_unchanged'] is True and
             canonical(compile_receipt['protected_inputs_before']) ==
             canonical(compile_receipt['protected_inputs_after']),
             'Original successful compiler/object evidence')
        for name, pair in expected_closure.items():
            need(set(pair) == {'source', 'object'} and
                 all(type(v) is str and re.fullmatch('[0-9a-f]{64}', v) is not None for v in pair.values()),
                 'Complete source/object identity')
            need(name not in pairs or canonical(pairs[name]) == canonical(pair), 'Conflicting shared dependency')
            pairs[name] = pair
        need(type(primary['protected_file_count']) is int and
             primary['protected_file_count'] == len(primary['protected_inputs']), 'Complete accepted report protection count')
        for records in (primary['protected_inputs'], invocation['protected_before'],
                        compile_receipt['protected_inputs_before'], primary.get('additional_protected_inputs', {})):
            add_protected(protected, records)

    clause_contract = contracts['clause_semantics']
    clause_pair = accepted_clause_semantics(package, binding['clause_semantics'], clause_contract, pairs)
    pairs[clause_contract['module']] = clause_pair
    original_rows = {row['module']: row for row in original['modules']}
    rows = {row['module']: row for row in inventory['modules']}
    recovered_rows = {row['module']: row for row in source_pins}
    need(len(original_rows) == 85 and len(rows) == len(pairs) == 87 and
         set(rows) == set(pairs) == set(reviewed_pairs) and
         set(rows) - set(original_rows) ==
         {contracts['groups']['numeric']['module'], clause_contract['module']} and
         canonical(pairs) == canonical(reviewed_pairs),
         'Exactly the original 85 modules plus accepted Numeric and ClauseSemantics')
    for name, previous in original_rows.items():
        row = rows[name]
        for key, value in previous.items():
            need(key in row and canonical(row[key]) == canonical(value),
                 'Frozen original import field changed: ' + name + ':' + key)
    for name, row in rows.items():
        need(canonical(pairs[name]) ==
             canonical({'source': row['source_sha256'], 'object': row['object_sha256']}),
             'Actual accepted pair exactly fills the original graph')
        need(type(row['object_bytes']) is int and row['object_bytes'] >= 64,
             'All imported objects have genuine sizes')
        expected = dict(recovered_rows[name])
        if name == clause_contract['module']:
            need(expected['source'] == clause_contract['original_source_path'] and
                 expected['object'] == clause_contract['original_object_path'] and
                 expected['direct_p196_imports'] == clause_contract['direct_p196_imports'],
                 'Recovered original ClauseSemantics path spellings and import graph')
            expected['source'] = clause_contract['canonical_source_path']
            expected['object'] = clause_contract['canonical_object_path']
        need(canonical(row) == canonical(expected), 'Only two exact-byte ClauseSemantics path aliases change')
        add_protected(protected, {row['source']: row['source_sha256'], row['object']: row['object_sha256']})
    need(inputs['status'] == 'FROZEN_ACCEPTED_IMPORTS_ONLY' and inputs['module'] == MODULE and
         inputs['source_sha256'] == plan['source_sha256'] and
         type(inputs['dependency_count']) is int and inputs['dependency_count'] == 87 and
         type(inputs['complete_closure_count']) is int and inputs['complete_closure_count'] == 88 and
         inputs['import_inventory_sha256'] == plan['inventory_sha256'] and
         inputs['requirements_sha256'] == plan['requirements_sha256'] and
         inputs['old_import_compiles'] == inputs['old_import_replays'] == 0 and
         inputs['new_target_compile_executed'] is False, 'Exact new compile input boundary')
    actual = {}
    for row in inputs['protected_files']:
        need(row['path'] not in actual, 'No duplicate compile protection path')
        add_protected(actual, {row['path']: row['sha256']})
    need(type(plan['protected_paths']) is int and plan['protected_paths'] == 2398 and
         len(actual) == plan['protected_paths'], 'Actual complete protected count')
    need(base['required_paths'] == len(base['destinations']) == 2340 and
         base['distinct_payloads'] == len(base['contents']) == 1372,
         'Complete already reviewed Numeric restoration base')
    for row in base['destinations']:
        add_protected(protected, {row['path']: row['sha256']})
    for desc in binding['groups'].values():
        for record in desc.values():
            add_protected(protected, {str(ROOT / 'profile_factored_numeric_correspondence/first_compile' /
                                          relative(record['path'])): record['sha256']})
    for record in binding['clause_semantics'].values():
        add_protected(protected, {str(ROOT / 'profile_factored_numeric_correspondence/first_compile' /
                                      relative(record['path'])): record['sha256']})
    for key in ('original_source_path', 'canonical_source_path'):
        add_protected(protected, {clause_contract[key]: clause_contract['source_sha256']})
    for key in ('original_object_path', 'canonical_object_path'):
        add_protected(protected, {clause_contract[key]: clause_contract['object_sha256']})
    add_protected(protected, {
        str(ROOT / 'profile_factored_numeric_correspondence/first_compile/source_api_review.json'): SOURCE_REVIEW_SHA})
    add_protected(protected, failure_protections)
    for row in previous_repair_requirements['destinations']:
        add_protected(protected, {row['path']: row['sha256']})
    add_protected(protected, repair_failure_protections)
    add_protected(protected, {
        str(ROOT / 'profile_factored_numeric_correspondence/resource_repair2_compile/source_api_review.json'):
        historical_plan['source_api_review_sha256']})
    need(all(row in requirements['destinations'] for row in previous_requirements['destinations']) and
         all(canonical(requirements['contents'][key]) == canonical(value)
             for key, value in previous_requirements['contents'].items()),
         'All original 2363 destinations and 1388 content locators are unchanged')
    need(all(row in requirements['destinations'] for row in previous_repair_requirements['destinations']) and
         all(canonical(requirements['contents'][key]) == canonical(value)
             for key, value in previous_repair_requirements['contents'].items()),
         'All original 2368 destinations and 1393 content locators are unchanged')
    add_protected(protected, transport_failure_protections)
    add_protected(protected, require_material_source_repair(package, plan, historical_plan,
                                                          requirements, inputs, inventory, contracts))
    need(canonical(actual) == canonical(protected),
         'Exact accepted base, same-byte aliases and actual-evidence protection union')
    destinations = requirements['destinations']
    restored = {row['path']: row['sha256'] for row in destinations}
    need(len(restored) == len(destinations) == len(actual) and
         canonical(restored) == canonical(actual) and
         requirements['required_paths'] == plan['protected_paths'] and
         requirements['accepted_dependencies'] == 87 and requirements['target_closure'] == 88 and
         type(plan['distinct_payloads']) is int and
         len(requirements['contents']) == requirements['distinct_payloads'] == plan['distinct_payloads'] and
         requirements['new_target_object_in_inputs'] is False,
         'Restoration covers exactly the complete new input map')
    for row in destinations:
        content = requirements['contents'][row['content_key']]
        need(row['sha256'] == row['content_key'] == content['sha256'] and
             type(row['bytes']) is int and row['bytes'] == content['bytes'], 'Exact restoration content binding')
    target_object = str(ROOT / 'anchored_successor_normalization/native/lean' /
                        Path(*MODULE.split('.')).with_suffix('.olean'))
    need(target_object not in actual, 'The new FactoredNumericCorrespondence object must not be supplied as an input')
    need(all(canonical(requirements['contents'][key]) == canonical(value) for key, value in base['contents'].items()),
         'Every original accepted content locator remains byte-exact')
    need(canonical(requirements['artifacts']) == canonical(base['artifacts']) and
         canonical(requirements['runtime']) == canonical(base['runtime']),
         'Original three artifact and runtime descriptors unchanged')
    return {'status': 'PASS_ACTUAL_NUMERIC_CLAUSE_SEMANTICS_AND_LOOKUP_REPAIR_BINDING',
            'accepted_dependency_modules': 87, 'complete_target_closure': 88,
            'protected_paths': len(actual), 'accepted_module_pins': pairs,
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}


def require_repair2_dependencies(package, plan):
    historical_package = package / 'history/accepted_lookup_key_meaning_repair1_operations'
    historical_plan = pinned_json(historical_package, 'plan.json',
                                  '54d79a7d1d9f02afa5255a11945cc265e31d9800c8388ff275daa009e9e3d850')
    accepted = require_previous_dependencies(historical_package, historical_plan)
    contract = pinned_json(package, 'material_source_repair_contract.json',
                           plan['material_source_repair_contract_sha256'])
    need(contract['schema'] == 'p196-factored-elaboration-repair2-compile-binding-v1' and
         contract['status'] == 'BOUND_REVIEWED_ELABORATION_REPAIR2_OLD_INTAKES_CLOSED' and
         contract['module'] == plan['module'] == MODULE and
         contract['module_count'] == plan['module_count'] == 1 and
         contract['endpoint_count'] == plan['endpoint_count'] == 4 and
         contract['endpoints'] == plan['endpoints'] and
         contract['source_commit'] == plan['compile_preparation_commit'] ==
         '59f3e4ddc147d02cb8015c9c101a6ffba58be34d' and
         contract['source']['sha256'] == plan['source_sha256'] ==
         '77bb13f15bf9a0b4f6ce2902b0db589078beaf1ca41f9c1055780c040de8f723' and
         contract['source']['bytes'] == plan['source_bytes'] == 22937 and
         contract['repair_index'] == plan['repair_index'] == 4 and
         contract['lookup_key_meaning_repair_index'] == plan['lookup_key_meaning_repair_index'] == 2,
         'Only the independently reviewed new elaboration repair is current')
    review = json.loads(read(package, contract['source_API']))
    request = json.loads(read(package, contract['source_review_request']))
    need(contract['required_source_API_fields'] == request['required_review_fields'] and
         len(contract['required_source_API_fields']) == 66,
         'All exact current source API consumer fields are retained')
    for key, value in contract['required_source_API_fields'].items():
        need(key in review and canonical(review[key]) == canonical(value), 'Current source API field: ' + key)
    need(review['reviewed_commit'] == contract['source_commit'] and
         contract['source_API_commit'] == contract['root_source_adoption_commit'] ==
         plan['root_source_adoption_commit'] == '0de945932f2f58fa80e4ebb78a527dc8b58f3660' and
         contract['source_API']['sha256'] == plan['source_api_review_sha256'] ==
         plan['root_source_adoption_sha256'] and review['all_checks_pass'] is True,
         'The genuine immutable Root source API verdict is bound')
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    old_inventory = pinned_json(historical_package, 'compile_source/harness/import_inventory.json',
                                historical_plan['inventory_sha256'])
    old_requirements = json.loads(read(package, contract['previous_operations_requirements']))
    old_inputs = json.loads(read(package, contract['previous_operations_inputs']))
    need(historical_plan == json.loads(read(package, contract['previous_operations_plan'])) and
         contract['previous_operations_commit'] == 'b3da51d3a420cca49d0d060fc50a9da56ed4ee29' and
         contract['previous_operations_gate_package'] ==
         'history/accepted_lookup_key_meaning_repair1_operations' and
         accepted['accepted_dependency_modules'] == inventory['accepted_dependency_modules'] ==
         binding['dependency_count'] == contracts['dependency_count'] == 87 and
         accepted['complete_target_closure'] == inventory['prospective_total_module_closure'] ==
         binding['complete_closure_count'] == contracts['target_closure'] == 88 and
         accepted['protected_paths'] == old_requirements['required_paths'] ==
         len(old_requirements['destinations']) == len(old_inputs['protected_files']) == 2398 and
         len(old_requirements['contents']) == old_requirements['distinct_payloads'] == 1422 and
         canonical(inventory['modules']) == canonical(old_inventory['modules']),
         'The entire accepted dependency gate and all 87 accepted pairs remain exact')
    record = json.loads(read(package, contract['source_record']))
    source_inventory = json.loads(read(package, contract['source_inventory']))
    source = read(package, {'path': 'compile_source/ProfileFactoredNumericCorrespondence.lean.txt',
                           'sha256': plan['source_sha256'], 'bytes': 22937})
    need(record['source']['sha256'] == source_inventory['source_sha256'] == digest(source) and
         source_inventory['source_bytes'] == 22937 and source_inventory['accepted_dependency_modules'] == 87 and
         source_inventory['prospective_total_module_closure'] == 88 and
         canonical(source_inventory['modules']) == canonical(inventory['modules']) and
         record['four_endpoint_statements_byte_identical'] is True and
         record['all_existing_definitions_byte_identical'] is True and
         record['original_87_import_rows_exact'] is True and
         record['same_M_rc_z_last_ids_assignment_retained'] is True and
         record['actual_numeric_interpretation_remains_required'] is True and
         record['current_new_source_compiler_calls'] == 0 and
         contracts['source_sha256'] == binding['source_sha256'] == plan['source_sha256'] and
         contracts['source_API_review']['sha256'] == contract['source_API']['sha256'],
         'Current mathematical source and precise conditional scope are retained')
    progress = json.loads(read(package, contract['progress']))
    limits = json.loads(read(package, contract['resource_limits']))
    fixed_limits = {'wall_seconds': 60, 'address_space_bytes': 8589934592, 'jobs': 1, 'stack_kib': 262144,
                    'max_rec_depth': 10000, 'max_heartbeats': 4000000,
                    'warning_as_error': True, 'limits_increased': False}
    need(canonical(limits) == canonical(contract['limits']) == canonical(review['limits']) ==
         canonical(record['resource_limits']) == canonical(fixed_limits) and
         progress['source']['sha256'] == plan['source_sha256'] and
         progress['source']['bytes'] == 22937 and progress['maximum_calls'] == len(progress['markers']) == 24 and
         progress['maximum_raw_marker_bytes'] == 1062 and progress['mode'] == 'EXISTING_STDERR_STREAM' and
         progress['fixed_path'] is None and progress['actual_emission_observed'] is False and
         contract['progress_markers'] == plan['progress_markers'] == 24 and
         contract['maximum_progress_raw_bytes'] == plan['maximum_progress_raw_bytes'] == 1062,
         'All progress markers and the original strict resource limits remain fixed')
    old_map = {row['path']: row['sha256'] for row in old_inputs['protected_files']}
    need(old_map == {row['path']: row['sha256'] for row in old_requirements['destinations']} and
         all(row in requirements['destinations'] for row in old_requirements['destinations']) and
         all(canonical(requirements['contents'][key]) == canonical(value)
             for key, value in old_requirements['contents'].items()) and
         canonical(requirements['runtime']) == canonical(old_requirements['runtime']) and
         canonical(requirements['artifacts']) == canonical(old_requirements['artifacts']),
         'All 2398 original destinations, 1422 locators and runtime/artifact descriptors remain exact')
    prior = json.loads(read(package, contract['original_failure_receipt']))
    failure = json.loads(read(package, contract['original_failure_verification']))
    intake = json.loads(read(package, contract['original_failure_binding']))
    decoded = json.loads(read(package, contract['original_decoded_inventory']))
    log = read(package, contract['original_failure_log'])
    snapshot = read(package, contract['original_failure_source'])
    expected = dict(old_map)
    target = ROOT / 'anchored_successor_normalization/native/lean' / Path(*MODULE.split('.')).with_suffix('.lean')
    expected[str(target)] = contract['previous_source_sha256']
    need(prior['schema'] == 'p196-owned-new-module-local-compile-v2' and
         prior['module'] == failure['module'] == MODULE and
         prior['status'] == failure['compiler_status'] == contract['original_failure_status'] == 'COMPILER_ERROR' and
         prior['returncode'] == failure['returncode'] == contract['original_returncode'] == 1 and
         prior['source_sha256'] == failure['source_sha256'] == historical_plan['source_sha256'] ==
         contract['previous_source_sha256'] == '252b86c23759212c343112569307aade5e4d6fd9c71a9a3c0efe20c019af1218' and
         digest(snapshot) == contract['previous_source_sha256'] and len(snapshot) == 22687 and
         prior['compiler_sha256'] == COMPILER and prior['harness_sha256'] == historical_plan['harness_sha256'] and
         prior['command'] == contract['original_command'] and prior['timeout_seconds'] == 60 and
         prior['virtual_memory_limit_bytes'] == 8589934592 and
         prior['protected_inputs_before'] == prior['protected_inputs_after'] == expected and
         len(expected) == contract['previous_compile_protections'] == 2399 and
         prior['protected_inputs_unchanged'] is True and prior['official_replay'] is False and
         prior['old_import_build'] is False and 'object_sha256' not in prior and 'object_bytes' not in prior and
         prior['compiler_log_sha256'] == contract['original_failure_log']['sha256'] == digest(log),
         'The exact failed original has no accepted object or endpoint')
    need(failure['status'] == 'VERIFIED_GENUINE_COMPILER_ERROR_NO_ACCEPTED_PROOF' and
         failure['failed'] == 0 and failure['target_compiled'] is False and failure['full_kernel_acceptance'] is False and
         failure['new_theorems_accepted'] == 0 and failure['protected_prior_paths'] == 2398 and
         failure['protected_compile_paths'] == 2399 and failure['progress_markers'] == 24 and
         failure['ordinary_Lean_errors'] == 4 and
         failure['activation'] == intake['source_commit'] == contract['original_source_commit'] ==
         '9bb3e15871371e3ccefca19640876f8a6a0c6c77' and
         failure['run_id'] == intake['run_id'] == contract['original_run_id'] == 51997610796 and
         failure['job_id'] == intake['job_id'] == contract['original_job_id'] == 160770028702 and
         failure['attempt'] == intake['attempt'] == contract['original_attempt'] == 1 and
         failure['original_intake_closed'] is intake['original_intake_closed'] is True and
         intake['closed'] is True and failure['original_log_requests'] == intake['original_log_requests'] == 1 and
         failure['decoder_invocations'] == intake['decoder_invocations'] == 1 and
         failure['artifact_reads'] == intake['original_artifact_reads'] == 0 and
         contract['original_failed_target_compiler_calls'] == 4 and
         contract['original_transport_failure_compiler_calls'] == 0,
         'The actual failed run and its permanently closed original intake are bound')
    need(type(decoded) is list and len(decoded) == 23 and
         len({row['role'] for row in decoded}) == 23 and
         all(next(row for row in decoded if row['role'] == role)['status'] == 'ABSENT_FROM_THIS_EXECUTION'
             for role in ['compiler_stage_object', 'compiled_only_report']),
         'Published role metadata confirms no object or compiled-only report')
    additions = {}
    for row in contract['added_protections']:
        read(package, row['package'])
        add_protected(additions, {row['destination']: row['package']['sha256']})
    need(len(additions) == 22 and not set(additions).intersection(old_map),
         'Exactly twenty-two new evidence aliases use fresh destinations')
    actual = {row['path']: row['sha256'] for row in requirements['destinations']}
    joined = dict(old_map)
    joined.update(additions)
    need(actual == joined == {row['path']: row['sha256'] for row in inputs['protected_files']} and
         len(actual) == len(requirements['destinations']) == requirements['required_paths'] ==
         len(inputs['protected_files']) == plan['protected_paths'] == contract['protected_paths'] == 2420 and
         len(requirements['contents']) == requirements['distinct_payloads'] == plan['distinct_payloads'] ==
         contract['payload_locators'] == 1444 and
         contract['prospective_compile_protections'] == plan['prospective_compile_protection_entries'] == 2421 and
         contract['current_requirements_sha256'] == plan['requirements_sha256'] and
         contract['current_execution_inputs_sha256'] == plan['execution_inputs_sha256'],
         'The complete current restoration and compiler protection maps agree')
    for row in requirements['destinations']:
        content = requirements['contents'][row['content_key']]
        need(row['sha256'] == row['content_key'] == content['sha256'] and
             type(row['bytes']) is int and row['bytes'] == content['bytes'],
             'Every current destination has the exact retained content locator')
    need(str(target.with_suffix('.olean')) not in actual and
         contract['new_target_compiler_limit'] == plan['hosted_target_compile_limit'] == 1 and
         contract['current_source_compiler_calls'] == contract['accepted_import_compiles'] ==
         contract['accepted_import_replays'] == contract['original_retries'] == 0 and
         contract['actual_compile'] is contract['actual_object'] is contract['actual_official_acceptance'] is None,
         'Only one future changed-source compile is permitted; no existing object is recompiled')
    for descriptor in (contract['source_derivation'], contract['source_preparation_manifest'], contract['source_readback'],
                       contract['diagnostic_edit_mapping'], contract['previous_operations_contracts'],
                       contract['previous_operations_source_peer'], contract['original_failure_diagnosis']):
        read(package, descriptor)
    return {'status': 'PASS_ACTUAL_NUMERIC_CLAUSE_SEMANTICS_AND_LOOKUP_REPAIR_BINDING',
            'accepted_dependency_modules': 87, 'complete_target_closure': 88,
            'protected_paths': len(actual), 'accepted_module_pins': accepted['accepted_module_pins'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}


def require_dependencies(package, plan):
    historical_package = package / 'history/accepted_lookup_key_meaning_repair2_operations'
    historical_plan = pinned_json(historical_package, 'plan.json',
                                  '5f3cadce90b669d59218eb8b452028677447988350c0f7889d7365b38f53a97e')
    accepted = require_repair2_dependencies(historical_package, historical_plan)
    contract = pinned_json(package, 'material_source_repair_contract.json',
                           plan['material_source_repair_contract_sha256'])
    need(contract['schema'] == 'p196-factored-abstract-selector-repair6-compile-binding-v1' and
         contract['status'] == 'BOUND_ROOT_REVIEWED_REPAIR6_REPAIR5_INTAKE_CLOSED' and
         contract['module'] == plan['module'] == MODULE and
         contract['module_count'] == plan['module_count'] == 1 and
         contract['endpoint_count'] == plan['endpoint_count'] == 4 and
         contract['endpoints'] == plan['endpoints'] and
         contract['source_commit'] == plan['compile_preparation_commit'] ==
         'f9593883009930807461cd5161456b6f62b2b2b5' and
         contract['source']['sha256'] == plan['source_sha256'] ==
         '35bf18745101cb13b06685fbfc50bea87a3f620529f4234f98e28491fc5f4235' and
         contract['source']['bytes'] == plan['source_bytes'] == 23918 and
         contract['lookup_key_meaning_repair_index'] == plan['lookup_key_meaning_repair_index'] == 6,
         'Only the exact independently reviewed abstract-selector repair6 source is current')
    review = json.loads(read(package, contract['source_API']))
    request = json.loads(read(package, contract['source_review_request']))
    root_review = json.loads(read(package, contract['root_source_adoption']))
    for key, value in contract['required_source_API_fields'].items():
        need(key in review and canonical(review[key]) == canonical(value), 'Current source API field: ' + key)
    for key, value in contract['required_root_source_fields'].items():
        need(key in root_review and canonical(root_review[key]) == canonical(value), 'Root source adoption: ' + key)
    need(request['required_status'] == review['status'] ==
         'PASS_FACTORED_NUMERIC_ABSTRACT_SELECTOR_REPAIR6_SOURCE_API' and
         request['source'] == review['source'] == contract['source'] and
         request['old_source'] == review['previous_source'] == contract['previous_source'] and
         request['module'] == MODULE and request['endpoint_count'] == 4 and
         request['endpoints'] == review['ordered_endpoints'] == plan['endpoints'] and
         request['accepted_imports'] == 87 and request['total_closure'] == 88 and
         len(request['required_checks']) == 6 and request['source_only'] is True and
         request['compiler_calls'] == 0 and request['actual_object'] is None and
         request['full_kernel_acceptance'] is False,
         'The actual source request schema and accepted API are bound without invented fields')
    need(contract['source_API_commit'] == root_review['independent_peer'] ==
         '1d4220e1ac4b35364c5de68e73f173c06675e1ea' and
         contract['root_source_adoption_commit'] == plan['root_source_adoption_commit'] ==
         'dab5f299256432c98f302f9e98bd0edb439f42b8' and
         contract['source_API']['sha256'] == plan['source_api_review_sha256'] ==
         root_review['independent_review']['sha'] and
         contract['root_source_adoption']['sha256'] == plan['root_source_adoption_sha256'] and
         review['reviewed_commit'] == root_review['source_commit'] == contract['source_commit'] and
         review['reviewed_tree'] == contract['source_tree'] == '8ed42949e3dd68eb3eb42c763ecfe674f7166c53' and
         review['source_status'] == 'UNCOMPILED' and review['actual_object'] is None and
         root_review['actual_object'] is None and review['full_kernel_acceptance'] is False and
         root_review['full_kernel_acceptance'] is False,
         'Independent source verdict and Root adoption are source-only, not accepted compilation')
    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])
    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])
    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])
    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])
    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])
    old_inventory = pinned_json(historical_package, 'compile_source/harness/import_inventory.json',
                                historical_plan['inventory_sha256'])
    donor_plan = json.loads(read(package, contract['donor_plan']))
    donor_requirements = json.loads(read(package, contract['donor_requirements']))
    donor_inputs = json.loads(read(package, contract['donor_inputs']))
    need(contract['donor_commit'] == 'c3ccb0ff314c99b9886bef7fe8eb8007f15e377c' and
         contract['historical_gate_package'] == 'history/accepted_lookup_key_meaning_repair2_operations' and
         accepted['accepted_dependency_modules'] == inventory['accepted_dependency_modules'] ==
         binding['dependency_count'] == contracts['dependency_count'] == 87 and
         accepted['complete_target_closure'] == inventory['prospective_total_module_closure'] ==
         binding['complete_closure_count'] == contracts['target_closure'] == 88 and
         donor_plan['protected_paths'] == donor_requirements['required_paths'] ==
         len(donor_requirements['destinations']) == len(donor_inputs['protected_files']) == 2461 and
         donor_plan['distinct_payloads'] == len(donor_requirements['contents']) ==
         donor_requirements['distinct_payloads'] == 1485 and
         canonical(inventory['modules']) == canonical(old_inventory['modules']),
         'The exact accepted87 imports and repair5 donor boundary remain bound')
    source_inventory = json.loads(read(package, contract['source_inventory']))
    preparation = json.loads(read(package, contract['source_preparation']))
    derivation = json.loads(read(package, contract['source_derivation']))
    source = read(package, {'path': 'compile_source/ProfileFactoredNumericCorrespondence.lean.txt',
                           'sha256': plan['source_sha256'], 'bytes': 23918,
                           'git_blob': '10b4e72493df78121ede34ca0edfe8ffda2b1c03'})
    need(preparation['source'] == derivation['current'] == contract['source'] and
         derivation['old'] == preparation['previous_source'] == contract['previous_source'] and
         preparation['source']['sha256'] == digest(source) and
         preparation['accepted_imports'] == source_inventory['accepted_dependency_modules'] == 87 and
         preparation['total_closure'] == source_inventory['prospective_total_module_closure'] == 88 and
         canonical(source_inventory['modules']) == canonical(inventory['modules']) and
         preparation['endpoints'] == review['ordered_endpoints'] == plan['endpoints'] and
         canonical(preparation['edits']) == canonical(derivation['replacements']) and
         len(derivation['replacements']) == review['exact_forward_edits'] == review['exact_scoped_inverse_edits'] == 3 and
         derivation['forward_exact'] is True and derivation['inverse_exact'] is True and
         preparation['forward_exact'] is True and preparation['inverse_exact'] is True and
         review['public_statement_bytes_unchanged'] is True and
         review['public_proof_bodies_unchanged'] is True and
         review['all_public_definition_bodies_unchanged'] is False and
         root_review['lookupKey_route_implementation_changed'] is True and
         root_review['empty_singleton_multiple_case_behavior_preserved'] is True and
         review['private_route_alias_proof'] == 'rfl' and
         contracts['source_sha256'] == binding['source_sha256'] == inputs['source_sha256'] == plan['source_sha256'] and
         inventory['source_sha256'] == plan['source_sha256'] and inventory['source_bytes'] == 23918 and
         contracts['source_API_review']['sha256'] == contract['source_API']['sha256'],
         'Actual repair6 schemas retain exact source, same case behavior and public endpoint assumptions')
    progress = json.loads(read(package, contract['progress']))
    limits = json.loads(read(package, contract['resource_limits']))
    fixed_limits = {'wall_seconds': 60, 'address_space_bytes': 8589934592, 'jobs': 1, 'stack_kib': 262144,
                    'max_rec_depth': 10000, 'max_heartbeats': 4000000,
                    'warning_as_error': True, 'limits_increased': False}
    need(canonical(limits) == canonical(contract['limits']) == canonical(fixed_limits) and
         review['timeout_seconds'] == plan['first_timeout_seconds'] == 60 and
         review['address_space_limit_bytes'] == plan['address_space_limit_bytes'] == 8589934592 and
         review['lean_threads'] == plan['lean_threads'] == 1 and
         review['stack_kib'] == plan['stack_kib'] == 262144 and review['warning_as_error'] is True and
         review['maxHeartbeats'] == 4000000 and review['maxRecDepth'] == 10000 and
         review['resource_limits_unchanged'] is True and preparation['no_resource_limit_increase'] is True and
         progress['source']['sha256'] == plan['source_sha256'] and progress['source']['bytes'] == 23918 and
         progress['maximum_calls'] == len(progress['markers']) == 24 and progress['maximum_raw_marker_bytes'] == 1062 and
         progress['mode'] == 'EXISTING_STDERR_STREAM' and progress['fixed_path'] is None and
         progress['actual_emission_observed'] is False and contract['progress_markers'] == plan['progress_markers'] == 24 and
         contract['maximum_progress_raw_bytes'] == plan['maximum_progress_raw_bytes'] == 1062,
         'Same progress markers, declared budgets and strict first-compile limits')
    old_map = {row['path']: row['sha256'] for row in donor_inputs['protected_files']}
    need(len(old_map) == 2461 and old_map ==
         {row['path']: row['sha256'] for row in donor_requirements['destinations']} and
         requirements['destinations'][:2461] == donor_requirements['destinations'] and
         inputs['protected_files'][:2461] == donor_inputs['protected_files'] and
         all(canonical(requirements['contents'][key]) == canonical(value)
             for key, value in donor_requirements['contents'].items()) and
         canonical(requirements['runtime']) == canonical(donor_requirements['runtime']) and
         canonical(requirements['artifacts']) == canonical(donor_requirements['artifacts']),
         'All2461 donor destinations and1485 locators remain exact')
    failure = json.loads(read(package, contract['independent_failure_review']))
    failure_root = json.loads(read(package, contract['root_failure_adoption']))
    primary = json.loads(read(package, contract['root_failure_verification']))
    for label, body, required in [('independent failure', failure, contract['required_independent_failure_fields']),
                                  ('Root failure adoption', failure_root, contract['required_root_failure_fields']),
                                  ('Root failure verification', primary, contract['required_primary_failure_fields'])]:
        for key, value in required.items():
            need(key in body and canonical(body[key]) == canonical(value), label + ': ' + key)
    need(failure['actual'] == failure_root['actual'] == primary['actual'] == contract['closed_predecessor_actual'] and
         failure['actual']['source_commit'] == '1950c8e9e8373f69138a2861dc2850826489b023' and
         failure['actual']['run_id'] == 52051094059 and failure['actual']['job_id'] == 160942069217 and
         failure['actual']['run_attempt'] == 1 and
         failure['source']['sha256'] == primary['source']['sha256'] == contract['previous_source']['sha256'] and
         failure['compiler_receipt']['sha256'] == contract['previous_receipt_sha256'] and
         failure['compiler_log']['sha256'] == primary['compiler_log_pin']['sha256'] == contract['previous_log_sha256'] and
         failure_root['independent_review'] == contract['independent_failure_commit'] and
         failure_root['independent_pin']['sha'] == contract['independent_failure_review']['sha256'] and
         failure_root['separate_material_source_repair'] == plan['compile_preparation_commit'] and
         root_review['current_failure_adoption'] == contract['root_failure_adoption_commit'] ==
         '7aa43671bb27f171cb67057a86651e738e39d34f' and
         failure['compiler_status'] == primary['compiler_status'] == failure_root['actual_status'] == 'TIMEOUT' and
         failure['returncode'] is primary['returncode'] is None and
         failure['actual_object'] is failure_root['actual_object'] is primary['actual_object'] is None and
         failure['exact_failed_command_not_inferred'] is primary['exact_failed_command_not_inferred'] is True,
         'Genuine closed repair5 timeout is retained without invented cause, original retry or validator replay')
    additions = {}
    for row in contract['added_protections']:
        read(package, row['package'])
        add_protected(additions, {row['destination']: row['package']['sha256']})
    need(len(additions) == contract['added_protection_count'] == 10 and not set(additions).intersection(old_map),
         'Every current evidence alias uses a fresh repair6 destination')
    actual = {row['path']: row['sha256'] for row in requirements['destinations']}
    joined = dict(old_map)
    joined.update(additions)
    need(actual == joined == {row['path']: row['sha256'] for row in inputs['protected_files']} and
         len(actual) == len(requirements['destinations']) == requirements['required_paths'] ==
         len(inputs['protected_files']) == plan['protected_paths'] == contract['protected_paths'] == 2471 and
         len(actual) == 2461 + contract['added_protection_count'] and
         len(requirements['contents']) == requirements['distinct_payloads'] == plan['distinct_payloads'] ==
         contract['payload_locators'] == 1495 and
         contract['prospective_compile_protections'] == plan['prospective_compile_protection_entries'] == len(actual) + 1 and
         contract['current_requirements_sha256'] == plan['requirements_sha256'] and
         contract['current_execution_inputs_sha256'] == plan['execution_inputs_sha256'],
         'Exact additive current destination, payload and protection maps')
    for row in requirements['destinations']:
        content = requirements['contents'][row['content_key']]
        need(row['sha256'] == row['content_key'] == content['sha256'] and
             type(row['bytes']) is int and row['bytes'] == content['bytes'], 'Exact current payload locator')
    target = ROOT / 'anchored_successor_normalization/native/lean' / Path(*MODULE.split('.')).with_suffix('.lean')
    need(str(target) not in actual and str(target.with_suffix('.olean')) not in actual and
         contract['new_target_compiler_limit'] == plan['hosted_target_compile_limit'] == 1 and
         contract['current_source_compiler_calls'] == contract['accepted_import_compiles'] ==
         contract['accepted_import_replays'] == contract['original_retries'] == 0 and
         contract['actual_compile'] is contract['actual_object'] is contract['actual_official_acceptance'] is None,
         'Exactly one future changed-source compile; no accepted-import reruns or unbound success')
    return {'status': 'PASS_ACTUAL_NUMERIC_CLAUSE_SEMANTICS_AND_LOOKUP_REPAIR_BINDING',
            'accepted_dependency_modules': 87, 'complete_target_closure': 88,
            'protected_paths': len(actual), 'accepted_module_pins': accepted['accepted_module_pins'],
            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}
