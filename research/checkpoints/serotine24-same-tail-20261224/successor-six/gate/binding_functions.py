#!/usr/bin/env python3
"""Source and acceptance bindings for the preserved d972 stage engine."""
def audit_text(module, symbols):
    assembly = read(ASSEMBLY)
    need(module == MODULE, 'Typed audit module differs')
    groups = [item for item in assembly['typed_audits'] if item['endpoints'] == symbols]
    need(len(groups) == 1, 'Expected one exact pre-reviewed typed audit group')
    item = groups[0]
    check_file(item['path'], item['sha256'])
    return Path(item['path']).read_text()


def verify_assembly(assembly):
    need(assembly['module'] == MODULE and assembly['source_sha256'] == SOURCE_SHA,
         'Successor source binding differs')
    for item in assembly['bound_files']:
        check_file(item['path'], item['sha256'])
    source = Path(assembly['source']).read_text()
    check_file(assembly['source'], SOURCE_SHA)
    need(imports(assembly['source']) == [CERT_MODULE], 'Successor import scope differs')
    original = Path(assembly['original_source']['path']).read_text()
    old = '  \u00b7 decide\n  \u00b7 decide\n'
    new = '  \u00b7 unfold GenuineGuards\n    decide\n  \u00b7 decide\n'
    need(original.count(old) == 1 and source == original.replace(old, new, 1),
         'Source is not the exact reviewed prospective guard-unfold insertion')
    headers = re.findall(r'(?m)^theorem[\s\S]*?:=\s*by', source)
    need(headers == assembly['theorem_headers'] ==
         re.findall(r'(?m)^theorem[\s\S]*?:=\s*by', original) and len(headers) == 6,
         'The six public theorem statements changed')
    need(not re.search(r'\b(?:sorry|admit|sorryAx)\b|(?m:^\s*(?:axiom|opaque)\b)', source),
         'Forbidden proof placeholder or new axiom')
    printed = re.findall(r'^#print axioms ([A-Za-z0-9_.]+)$', source, re.M)
    need([assembly['namespace'] + '.' + name for name in printed] == assembly['endpoints'],
         'Compiled endpoint inventory differs')
    audit_manifest = read(assembly['audit_manifest']['path'])
    need(audit_manifest['source_sha256'] == SOURCE_SHA and audit_manifest['module'] == MODULE,
         'Original expected-type audit source binding differs')
    need([item['endpoint'] for item in audit_manifest['endpoints']] == assembly['endpoints'] and
         len(audit_manifest['groups']) == len(assembly['typed_audits']) == 2,
         'Original audit inventory differs')
    for item, previous in zip(assembly['typed_audits'], audit_manifest['groups']):
        need(item['sha256'] == previous['sha256'] and item['endpoints'] == previous['endpoints'],
             'Original typed group identity changed')
        audit = audit_text(MODULE, item['endpoints'])
        need(len(re.findall(r'^example\b', audit, re.M)) == 3 and
             re.findall(r'^#print axioms ([A-Za-z0-9_.]+)$', audit, re.M) == item['endpoints'],
             'Typed group examples or axiom inventory differs')
        need(imports(item['path']) == [MODULE], 'Typed audit imports another module')
    review = read(assembly['source_review']['path'])
    need(review['status'] == 'SOURCE_REVIEW_PASS_UNCOMPILED' and
         review['source_sha256'] == SOURCE_SHA and
         review['audit_manifest_sha256'] == assembly['audit_manifest']['sha256'] and
         review['unchanged_public_endpoints'] == 6 and review['native_processes_launched'] == 0,
         'Independent frozen source and explicit-type review differs')
    return {'status': 'EXACT_REVIEWED_SUCCESSOR_SOURCE_AND_TWO_TYPED_AUDITS',
            'module': MODULE, 'source_sha256': SOURCE_SHA, 'endpoints': 6,
            'new_proof_credit': 0, 'old_rebuilds': 0, 'old_replays': 0}


def review_identities():
    return {'module': MODULE, 'controller_sha256': sha(__file__), 'source_sha256': SOURCE_SHA,
            'input_manifest_sha256': INPUT_SHA, 'assembly_sha256': ASSEMBLY_SHA,
            'endpoint_manifest_sha256': ENDPOINTS_SHA, 'dependency_manifest_sha256': DEPENDENCIES_SHA,
            'limits': LIMITS, 'baseline_engine_sha256': BASELINE_ENGINE_SHA,
            'prior_accepted_source_sha256': CERT_SOURCE_SHA,
            'prior_accepted_object_sha256': CERT_OBJECT_SHA}


def verify_certificate(dependency):
    certificate = dependency['accepted_certificate']
    for item in dependency['acceptance_files']:
        check_file(item['path'], item['sha256'])
    need(certificate['permanent_commit'] == '846c34444dbb2de1ee763d3ffa552682e810fc83' and
         certificate['module'] == CERT_MODULE and certificate['source_sha256'] == CERT_SOURCE_SHA and
         certificate['object_sha256'] == CERT_OBJECT_SHA, 'Accepted V2 identity differs')
    intake = read(certificate['intake']['path'])
    acceptance = read(certificate['acceptance']['path'])
    root_review = read(certificate['root_review']['path'])
    protocol = read(certificate['protocol_review']['path'])
    need(intake['status'] == 'STRICT_SAME_OBJECT_REPLAY_ALL31_IMPORTED_AUDITS_PASS' and
         acceptance['status'] == 'FULL_GATE_PASS' and
         protocol['status'] == 'ACTUAL_ALL13_SEALS_JOURNALS_IMPORTS_PASS' and
         root_review['status'] == 'PASS_ACTUAL_SOURCE_OBJECT_RECEIPTS_AND31_IMPORTED_AXIOMS',
         'The prior accepted object has no exact actual full-verification evidence')
    for value in [intake, acceptance, root_review, protocol]:
        need(value['source_sha256'] == CERT_SOURCE_SHA and value['object_sha256'] == CERT_OBJECT_SHA,
             'Prior source/object binding differs')
    need(root_review['acceptance_sha256'] == protocol['acceptance_receipt_sha256'] ==
         intake['full_gate_acceptance_sha256'] == certificate['acceptance']['sha256'],
         'Prior independent reviews bind another acceptance receipt')
    need(acceptance['accepted_stage_count'] == protocol['accepted_stages'] == root_review['actual_stages'] == 13 and
         len(acceptance['endpoints']) == protocol['accepted_endpoints'] == root_review['imported_endpoint_count'] == 31,
         'Prior actual stage or endpoint count differs')
    need(acceptance['old_proofs_rebuilt'] == acceptance['old_proofs_replayed'] ==
         root_review['new_native_processes_during_review'] == 0,
         'Unexpected prior dependency replay or review execution')
    for kind in ['source', 'object']:
        check_file(certificate[kind]['path'], certificate[kind + '_sha256'])
    original_prefix = certificate['original_gate_root'] + '/'
    snapshot = Path(certificate['snapshot_root'])
    def local(original):
        need(original.startswith(original_prefix), 'Prior receipt escaped its exact gate root')
        path = snapshot / 'gate' / original[len(original_prefix):]
        if not path.exists() and path.suffix == '.lean':
            path = Path(str(path) + '.txt')
        regular(path)
        return path
    endpoints = acceptance['endpoints']
    stages = ['compile', 'replay'] + ['audit-group' + str(i).zfill(2) for i in range(11)]
    need(set(acceptance['receipts']) == set(stages), 'Prior stage receipt set differs')
    imported = {}
    for index, stage in enumerate(stages):
        reference = acceptance['receipts'][stage]
        receipt = local(reference['path'])
        check_file(receipt, reference['sha256'])
        record = read(receipt)
        symbols = endpoints if stage == 'compile' else [] if stage == 'replay' else endpoints[3*(index-2):3*(index-2)+3]
        need(record['status'] == 'PASS' and type(record['returncode']) is int and record['returncode'] == 0 and
             record['stage'] == stage and record['module'] == CERT_MODULE and record['symbols'] == symbols and
             record['object_sha256'] == CERT_OBJECT_SHA and record['native_processes_started'] == 1,
             'Prior actual stage binding differs')
        need(all(record[key] is False for key in ['timed_out', 'deadline_overrun',
             'collection_deadline_overrun', 'postcheck_deadline_overrun']) and record['execution_error'] is None,
             'Prior stage was incomplete or exceeded a deadline')
        log = local(record['log'])
        check_file(log, record['log_sha256'])
        if stage.startswith('audit'):
            need(axiom_inventory(log.read_text(), symbols) == record['axioms'], 'Prior imported axioms differ')
            imported.update(record['axioms'])
        completion = receipt.parent / 'completion.json'
        completed = read(completion)
        observed = read(snapshot / 'gate/invocations' / ('attempt' + str(index+1).zfill(3)) /
                        ('observed-stage-' + str(index).zfill(2) + '.json'))
        need(completed['status'] == 'PASS' and completed['stage_receipt'] == reference and
             completed['object_sha256'] == CERT_OBJECT_SHA and observed['status'] == 'STAGE_COMPLETIONS_OBSERVED',
             'Prior completion seal or journal differs')
        need(len(observed['stage_completions']) == 1, 'Prior observation inventory differs')
        item = observed['stage_completions'][0]
        need(item['stage_receipt'] == reference and item['completion_receipt']['sha256'] == sha(completion) and
             completed['completed_monotonic'] <= item['observed_monotonic'] <= record['stage_deadline_monotonic'],
             'Prior actual post-seal observation differs')
    need(set(imported) == set(endpoints), 'Prior imported endpoint coverage differs')
    return {'status': 'PASS_PRIOR_ACTUAL13_STAGE31_ENDPOINT_CERTIFICATE',
            'source_sha256': CERT_SOURCE_SHA, 'object_sha256': CERT_OBJECT_SHA,
            'permanent_commit': certificate['permanent_commit'], 'new_native_processes': 0}


def bridge_gate():
    """Preserve the engine hook; its prerequisite is now the fully accepted V2 object."""
    try:
        check_file(DEPENDENCIES, DEPENDENCIES_SHA)
        dependency = read(DEPENDENCIES)
        old = {entry['module']: entry for entry in read(dependency['prior_input_manifest']['path'])['imports']}
        accepted = {entry['module']: entry for entry in dependency['accepted_imports']}
        need(len(old) == 155 and len(accepted) == len(dependency['accepted_imports']) == 156,
             'Expected the unchanged155 accepted imports plus accepted V2')
        for name, original in old.items():
            need(name in accepted, 'Missing prior accepted pair')
            for key in ['source_sha256', 'object_sha256', 'imports']:
                need(accepted[name][key] == original[key], 'Prior accepted import changed: ' + name)
        need(set(accepted) == set(old) | {CERT_MODULE}, 'Additional unaccepted import')
        need(accepted[CERT_MODULE]['source_sha256'] == CERT_SOURCE_SHA and
             accepted[CERT_MODULE]['object_sha256'] == CERT_OBJECT_SHA and
             accepted[CERT_MODULE]['imports'] == imports(dependency['accepted_certificate']['source']['path']),
             'Accepted V2 import binding differs')
        result = verify_certificate(dependency)
        return {'status': 'PASS', 'references': dependency['acceptance_files'], 'errors': [],
                'accepted_pairs': 156, 'accepted_certificate': result, 'new_native_processes': 0}
    except (GateError, OSError, KeyError, ValueError, RuntimeError) as error:
        return {'status': 'INVALID', 'references': [], 'errors': [str(error)]}


def configuration():
    for path, expected in [(INPUT, INPUT_SHA), (ASSEMBLY, ASSEMBLY_SHA),
                           (ENDPOINTS, ENDPOINTS_SHA), (DEPENDENCIES, DEPENDENCIES_SHA)]:
        check_file(path, expected)
    manifest, assembly, dependency = read(INPUT), read(ASSEMBLY), read(DEPENDENCIES)
    need(manifest['overlay'] == str(OVERLAY) and manifest['runtime'] == RUNTIME and manifest['limits'] == LIMITS,
         'Sole overlay, runtime, or resource limits differ')
    for key, path, expected in [('assembly_manifest', ASSEMBLY, ASSEMBLY_SHA),
                                ('endpoint_manifest', ENDPOINTS, ENDPOINTS_SHA),
                                ('dependency_manifest', DEPENDENCIES, DEPENDENCIES_SHA)]:
        need(manifest[key] == {'path': str(path), 'sha256': expected}, 'Manifest reference differs: ' + key)
    target = manifest['target']
    need(target['module'] == MODULE and target['source_sha256'] == SOURCE_SHA and target['source'] == assembly['source'],
         'Target source identity differs')
    need(target['compile_source'] == str(OVERLAY / relative(MODULE, '.lean')) and
         target['object'] == str(OVERLAY / relative(MODULE, '.olean')), 'New target paths differ')
    need(target['endpoints'] == assembly['endpoints'] and len(target['endpoints']) == 6,
         'Six-endpoint scope differs')
    need(read(ENDPOINTS) == {'module': MODULE, 'source_sha256': SOURCE_SHA,
         'assembly_sha256': ASSEMBLY_SHA, 'endpoints': target['endpoints']}, 'Endpoint manifest differs')
    need(manifest.get('prospective_only') is True and manifest.get('slot_assigned') is False and
         manifest.get('slot_claimed') is False and manifest.get('native_processes_launched') == 0,
         'Frozen preparation must record no native execution or allocated slot')
    need(manifest['preserved_history'] == assembly['preserved_history'], 'Preserved source history differs')
    accepted = {entry['module']: entry for entry in dependency['accepted_imports']}
    need(len(manifest['imports']) == manifest['accepted_old_import_count'] == len(accepted) == 156,
         'Accepted dependency count differs')
    seen = set()
    for entry in manifest['imports']:
        module = entry['module']
        need(module not in seen and module != MODULE and module in accepted, 'Duplicate or unaccepted dependency')
        seen.add(module)
        need(entry['source'] == str(OVERLAY / relative(module, '.lean')) and
             entry['object'] == str(OVERLAY / relative(module, '.olean')), 'Input outside the sole overlay')
        for key in ['source_sha256', 'object_sha256', 'imports']:
            need(entry[key] == accepted[module][key], 'Accepted pair binding differs: ' + module)
    check_runtime()
    manifest['assembly_verification'] = verify_assembly(assembly)
    manifest['input_manifest_sha256'] = sha(INPUT)
    manifest['independent_delta_review'] = delta_review_status()
    return manifest
