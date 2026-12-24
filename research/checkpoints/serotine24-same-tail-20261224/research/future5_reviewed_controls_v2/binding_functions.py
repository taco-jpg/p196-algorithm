#!/usr/bin/env python3
"""Binding functions inserted into the unchanged reviewed 11dc stage engine."""
def audit_text(module, symbols):
    assembly = read(ASSEMBLY)
    need(module == MODULE and symbols == assembly['endpoints'], 'Grouped typed audit scope differs')
    item = assembly['typed_audit']
    check_file(item['path'], item['sha256'])
    return Path(item['path']).read_text()


def verify_assembly(assembly):
    check_file(SPEC, SPEC_SHA)
    spec = read(SPEC)
    capsule = spec['capsules'][CAPSULE_KEY]
    need(capsule['module'] == MODULE and capsule['source_sha256'] == SOURCE_SHA, 'Capsule source differs')
    for item in assembly['bound_files']:
        check_file(item['path'], item['sha256'])
    source = Path(assembly['source']).read_text()
    check_file(assembly['source'], SOURCE_SHA)
    need(assembly['endpoints'] == capsule['endpoints'] == assembly['compile_endpoints'], 'Endpoint scope differs')
    headers = re.findall(r'(?m)^theorem[\s\S]*?:=\s*by', source)
    need(headers == assembly['theorem_headers'] and len(headers) == len(assembly['endpoints']), 'Exact theorem headers differ')
    need(imports(assembly['source']) == capsule['imports'], 'Source imports differ')
    need(not re.search(r'\b(?:sorry|admit|sorryAx)\b|(?m:^\s*(?:axiom|opaque)\b)', source), 'Forbidden proof placeholder or new axiom')
    printed = re.findall(r'^#print axioms ([A-Za-z0-9_.]+)$', source, re.M)
    need([capsule['namespace'] + '.' + name for name in printed] == assembly['compile_endpoints'], 'Printed endpoint inventory differs')
    review = read(assembly['source_review']['path'])
    if CAPSULE_KEY == 'physical':
        need(review['source']['sha256'] == SOURCE_SHA and review['endpoint_count'] == 2 and
             review['native_processes_launched'] == 0, 'Original physical source review differs')
    elif CAPSULE_KEY == 'forced':
        old = Path(assembly['original_source']['path']).read_text()
        need(review['source']['sha256'] == assembly['original_source']['sha256'], 'Original forced review differs')
        need(old.count('  by_contra hnone\n') == 1 and old.count('    by_contra hne\n') == 1, 'Expected two old tactic sites')
        repaired = old.replace('  by_contra hnone\n', '  apply Classical.byContradiction\n  intro hnone\n').replace(
            '    by_contra hne\n', '    apply Classical.byContradiction\n    intro hne\n')
        need(source == repaired and re.findall(r'(?m)^theorem[\s\S]*?:=\s*by', old) == headers,
             'Forced source exceeds the exact two-site proof-body repair')
        patch = ''.join(difflib.unified_diff(old.splitlines(keepends=True), source.splitlines(keepends=True),
                   fromfile='original/EightBulkForcedPrefixInletMismatch.lean',
                   tofile='repaired/EightBulkForcedPrefixInletMismatch.lean'))
        need(Path(assembly['repair_patch']['path']).read_text() == patch, 'Repair patch differs')
        repair_review = read(assembly['repair_review']['path'])
        need(repair_review['status'] == 'PASS_SOURCE_REPAIR_REVIEW_NATIVE_PENDING' and
             repair_review['original_source_sha256'] == assembly['original_source']['sha256'] and
             repair_review['repaired_source_sha256'] == SOURCE_SHA and
             repair_review['patch_sha256'] == assembly['repair_patch']['sha256'] and
             repair_review['original_source_review_sha256'] == assembly['source_review']['sha256'] and
             repair_review['actual_old_or_new_forced3_compile_attempt'] is False,
             'Independent prospective repair review differs')
        need(repair_review['unchanged_theorem_headers'] == repair_review['unchanged_imported_explicit_type_audits'] == 3,
             'Repair review endpoint count differs')
    else:
        raise GateError('Unreviewed capsule key')
    audit = audit_text(MODULE, assembly['endpoints'])
    need(len(re.findall(r'^example\b', audit, re.M)) == len(headers), 'Typed audit example count differs')
    need(re.findall(r'^#print axioms ([A-Za-z0-9_.]+)$', audit, re.M) == assembly['endpoints'], 'Typed audit endpoint inventory differs')
    need(assembly['typed_audit_headers'] == [h.replace('theorem ' + name, 'example', 1)
         for h, name in zip(headers, capsule['short_names'])], 'Typed audit headers differ from original theorem statements')
    for header in assembly['typed_audit_headers']:
        need(audit.count(header) == 1, 'Intended theorem type absent from imported audit')
    return {'status': 'EXACT_REVIEWED_SOURCE_AND_TYPED_AUDITS', 'module': MODULE,
            'source_sha256': SOURCE_SHA, 'endpoints': len(headers), 'new_proof_credit': 0,
            'old_rebuilds': 0, 'old_replays': 0, 'prospective_source_repair': CAPSULE_KEY == 'forced'}


def review_identities():
    return {'module': MODULE, 'controller_sha256': sha(__file__), 'source_sha256': SOURCE_SHA,
            'input_manifest_sha256': INPUT_SHA, 'assembly_sha256': ASSEMBLY_SHA,
            'endpoint_manifest_sha256': ENDPOINTS_SHA, 'dependency_manifest_sha256': DEPENDENCIES_SHA,
            'capsule_specification_sha256': SPEC_SHA, 'limits': LIMITS,
            'baseline_engine_sha256': '11dcd0a991f7dc26100d4d6fb007e53a3225473bdf64d38ec866999131b544f6'}


def verify_certificate(dependency):
    certificate = dependency['accepted_certificate']
    intake = read(certificate['intake']['path'])
    acceptance = read(certificate['acceptance']['path'])
    root_review = read(certificate['root_review']['path'])
    protocol = read(certificate['protocol_review']['path'])
    need(certificate['permanent_commit'] == '41e3e67fadd0669251b840f6ae17c0d42856887f', 'Prior publication differs')
    need(intake['status'] == 'PASS_PRIOR_ACCEPTED_MODULE' and acceptance['status'] == 'FULL_GATE_PASS',
         'Certificate has no actual full native acceptance')
    need(acceptance['accepted_stage_count'] == 13 and len(acceptance['endpoints']) == 31,
         'Prior complete stage/endpoint inventory differs')
    need(root_review['status'] == 'PASS_ACTUAL_RECEIPT_SOURCE_OBJECT_AND31_AUDIT_BINDING' and
         protocol['status'] == 'PASS_ACTUAL_PROTOCOL_CROSSCHECK', 'Prior independent actual reviews differ')
    for value in [intake, acceptance, root_review, protocol]:
        need(value['source_sha256'] == certificate['source_sha256'] and
             value['object_sha256'] == certificate['object_sha256'], 'Prior accepted pair binding differs')
    for value in [root_review, protocol]:
        need(value['acceptance_sha256'] == certificate['acceptance']['sha256'], 'Prior acceptance review differs')
    need(intake['imported_endpoint_count'] == protocol['imported_endpoint_count'] == 31,
         'Prior imported endpoint count differs')
    for key in ['source', 'object']:
        check_file(certificate[key]['path'], certificate[key + '_sha256'])
    # This is the already-published read-only receipt validator, never a proof replay.
    import contextlib, io, runpy
    old_popen, old_run = subprocess.Popen, subprocess.run
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            runpy.run_path(certificate['protocol_validator']['path'], run_name='prior_receipt_check_only')
    finally:
        subprocess.Popen, subprocess.run = old_popen, old_run
    check_file(certificate['protocol_review']['path'], certificate['protocol_review']['sha256'])
    return {'status': 'PASS_PRIOR_ACTUAL_13_STAGE_31_ENDPOINT_CERTIFICATE',
            'source_sha256': certificate['source_sha256'], 'object_sha256': certificate['object_sha256'],
            'permanent_commit': certificate['permanent_commit'], 'new_native_processes': 0}


def dependency_gate():
    try:
        check_file(DEPENDENCIES, DEPENDENCIES_SHA)
        dependency = read(DEPENDENCIES)
        for item in dependency['acceptance_files']:
            check_file(item['path'], item['sha256'])
        old103 = {x['module']: x for x in read(dependency['original103_input']['path'])['imports']}
        old154 = {x['module']: x for x in read(dependency['original154_dependency']['path'])['accepted_imports']}
        approved_sources = {x['module']: x['source_sha256'] for x in
            read(dependency['source_closure_review']['path'])['dependency_closure']['accepted_project_sources']}
        need(len(old103) == 103 and len(old154) == 154 and len(approved_sources) == 112,
             'Prior accepted closure inventories differ')
        actual = {x['module']: x for x in dependency['accepted_imports']}
        need(len(actual) == 113 and len(dependency['accepted_imports']) == 113, 'Expected exact113 dependency pairs')
        for name, source_pin in approved_sources.items():
            original = old103.get(name) or old154.get(name)
            need(original is not None and name in actual, 'Unaccepted old dependency: ' + name)
            for key in ['source_sha256', 'object_sha256', 'imports']:
                need(actual[name][key] == original[key], 'Prior accepted pair differs: ' + name)
            need(actual[name]['source_sha256'] == source_pin, 'Source-review closure differs: ' + name)
        certificate = dependency['accepted_certificate']
        name = certificate['module']
        need(set(actual) == set(approved_sources) | {name}, 'Extra or missing accepted dependency')
        need(actual[name]['source_sha256'] == certificate['source_sha256'] and
             actual[name]['object_sha256'] == certificate['object_sha256'] and
             actual[name]['imports'] == imports(certificate['source']['path']), 'Actual certificate import pair differs')
        result = verify_certificate(dependency)
        return {'status': 'PASS', 'accepted_pairs': 113, 'old_accepted_pairs': 112,
                'accepted_certificate': result, 'new_mathematical_credit': 0, 'errors': []}
    except (GateError, OSError, KeyError, ValueError, RuntimeError) as error:
        return {'status': 'INVALID', 'errors': [str(error)]}

