def require_additional_full_dependencies(package, plan):
    need(plan['additional_full_acceptance_pending'] is False,
         'Native and Edge FULL bindings must be genuine before provider or restoration calls')
    gate = load_json(package / 'additional_full_gates.json', plan['additional_full_gates_sha256'])
    modules = [
        'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSuccessorNormalization',
        'P196.FoldedDFAMonitor.NativeEncodingCompleteness.EdgeAcceptanceContinuation',
    ]
    need(gate['schema'] == 'p196-native-edge-admission-bridge-additional-full-dependency-gates-v1' and
         gate['status'] == 'BOUND_GENUINE_NATIVE_AND_EDGE_FULL_ACCEPTANCE' and
         gate['module'] == MODULE and gate['full_acceptance_pending'] is False and
         gate['required_modules'] == modules and len(gate['gates']) == 2 and
         [row['module'] for row in gate['gates']] == modules,
         'Exactly the two additional actual dependency gates')
    scopes = [
        ('d3152b390823732daa0df3232eaea02072d2ce31205e9f79b8aa0ab6a7865c77', 14005, 13, 14, [
            'Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization.valid_fold_ready',
            'Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization.successor_fold_eq_stepWord',
            'Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization.native_edge_admitted']),
        ('e1aee1a846b632797a150ec52a7b2bfb8c79fbd5ad8e2c9cf1e89e14c3a2f362', 14846, 31, 32, [
            'Agent104.DFASafety.NativeCNF.EdgeAcceptanceContinuation.acceptance_cache_reuse',
            'Agent104.DFASafety.NativeCNF.EdgeAcceptanceContinuation.edge_delta_relabel',
            'Agent104.DFASafety.NativeCNF.EdgeAcceptanceContinuation.checked_edge_preserves_same_assignment',
            'Agent104.DFASafety.NativeCNF.EdgeAcceptanceContinuation.checked_edge_trace_preserves_same_assignment']),
    ]

    def selected(document, path):
        need(type(path) is list and 1 <= len(path) <= 8 and
             all(type(key) is str and 1 <= len(key) <= 128 for key in path),
             'Bounded actual dependency field selector')
        value = document
        for key in path:
            need(type(value) is dict and key in value, 'Actual dependency field is present')
            value = value[key]
        return value

    output = {}
    roles = ('root_full_acceptance', 'primary', 'official_receipt',
             'invocation_receipt', 'official_report')
    for number, row in enumerate(gate['gates']):
        source_sha, source_bytes, dependencies, closure, endpoints = scopes[number]
        need(row['full_acceptance_pending'] is False and row['source_sha256'] == source_sha and
             row['source_bytes'] == source_bytes and row['accepted_dependencies'] == dependencies and
             row['target_closure'] == closure and row['endpoint_count'] == len(endpoints) and
             row['endpoints'] == endpoints and
             type(row['object_sha256']) is str and
             re.fullmatch('[0-9a-f]{64}', row['object_sha256']) is not None and
             type(row['object_bytes']) is int and row['object_bytes'] >= 64 and
             type(row['compile_receipt_sha256']) is str and
             re.fullmatch('[0-9a-f]{64}', row['compile_receipt_sha256']) is not None,
             'Exact source, actual object and accepted scope')
        need(type(row['actual_full_acceptance_commit']) is str and
             re.fullmatch('[0-9a-f]{40}', row['actual_full_acceptance_commit']) is not None and
             type(row['actual_official_source_commit']) is str and
             re.fullmatch('[0-9a-f]{40}', row['actual_official_source_commit']) is not None and
             type(row['actual_run_id']) is int and row['actual_run_id'] > 0 and
             type(row['actual_job_id']) is int and row['actual_job_id'] > 0 and
             type(row['actual_attempt']) is int and row['actual_attempt'] == 1 and
             row['old_import_compiles'] == row['old_proof_replays'] == 0,
             'Genuine original acceptance and source/run/job binding')
        need(set(row['actual']) == set(row['schemas']) == set(row['statuses']) == set(roles),
             'Complete five-role actual dependency evidence')
        documents, pins = {}, {}
        directory = 'reference/' + ('native_full' if number == 0 else 'edge_full') + '/'
        for role in roles:
            item = row['actual'][role]
            need(type(item) is dict and set(item) == {'path', 'sha256', 'bytes'} and
                 item['path'] == directory + role + '.json' and
                 type(item['bytes']) is int and 0 < item['bytes'] <= (4 << 20) and
                 type(item['sha256']) is str and
                 re.fullmatch('[0-9a-f]{64}', item['sha256']) is not None,
                 'Exact regular original dependency evidence descriptor')
            document = load_json(checked(package / safe_relative(item['path']),
                                         item['sha256'], item['bytes']))
            need(type(document) is dict and type(row['schemas'][role]) is str and
                 document.get('schema') == row['schemas'][role] and
                 type(row['statuses'][role]) is str and
                 document.get('status') == row['statuses'][role],
                 'Exact original schema and actual status')
            documents[role], pins[role] = document, item['sha256']
        expected_root = {
            'module': row['module'], 'source_sha256': source_sha,
            'object_sha256': row['object_sha256'], 'object_bytes': row['object_bytes'],
            'compile_receipt_sha256': row['compile_receipt_sha256'],
            'primary_sha256': pins['primary'], 'official_receipt_sha256': pins['official_receipt'],
            'invocation_receipt_sha256': pins['invocation_receipt'],
            'official_report_sha256': pins['official_report'],
            'full_kernel_acceptance': True, 'official_replay_count': 1,
            'endpoints': endpoints, 'accepted_dependencies': dependencies, 'target_closure': closure,
        }
        expected_primary = {key: expected_root[key] for key in
                            ('module', 'source_sha256', 'object_sha256', 'object_bytes')}
        if number == 0:
            expected_primary['compile_receipt_sha256'] = row['compile_receipt_sha256']
            expected_primary['all_checks_pass'] = True
        else:
            expected_primary.update({
                'checks_total': 52, 'checks_pass': 52,
                'official_receipt_sha256': pins['official_receipt'],
                'official_report_sha256': pins['official_report'],
                'invocation_receipt_sha256': pins['invocation_receipt'],
            })
        for role, field, expected in (
                ('root_full_acceptance', 'root_selectors', expected_root),
                ('primary', 'primary_selectors', expected_primary)):
            need(type(row[field]) is dict and set(row[field]) == set(expected),
                 'Every required same-object FULL selector is explicit')
            for key, value in expected.items():
                actual = selected(documents[role], row[field][key])
                need(type(actual) is type(value) and actual == value,
                     'Exact same-object actual FULL selector')
        for role in ('root_full_acceptance', 'primary'):
            document = documents[role]
            need(document['source_commit'] == row['actual_official_source_commit'] and
                 document['run_id'] == row['actual_run_id'] and document['job_id'] == row['actual_job_id'] and
                 document['attempt'] == row['actual_attempt'],
                 'Same original source run job and attempt in each actual acceptance record')
        report = documents['official_report']
        need(report['source_commit'] == row['actual_official_source_commit'] and
             report['run_id'] == row['actual_run_id'] and report['run_attempt'] == row['actual_attempt'],
             'Same original source run and attempt in the completed dependency report')
        need(report['module'] == row['module'] and report['source_sha256'] == source_sha and
             report['object_sha256'] == row['object_sha256'] and
             report['object_bytes'] == row['object_bytes'] and
             report['original_compile_receipt_sha256'] == row['compile_receipt_sha256'] and
             report['source_recompiles'] == report['old_import_compiles'] == report['old_proof_replays'] == 0 and
             report['same_object_replays'] == 1 and
             type(report['complete_closure']) is dict and len(report['complete_closure']) == closure,
             'Original completed dependency report and exact closure')
        for module, pair in report['complete_closure'].items():
            need(type(module) is str and module.startswith('P196.') and
                 type(pair) is dict and set(pair) == {'source', 'object'} and
                 all(type(pin) is str and re.fullmatch('[0-9a-f]{64}', pin) is not None
                     for pin in pair.values()), 'Exact dependency source/object pair')
        need(report['complete_closure'][row['module']] ==
             {'source': source_sha, 'object': row['object_sha256']},
             'Same actual new dependency pair')
        output[row['module']] = {
            'source_sha256': source_sha, 'object_sha256': row['object_sha256'],
            'object_bytes': row['object_bytes'], 'complete_closure': report['complete_closure'],
            'actual_evidence_sha256': pins, 'old_import_compiles': 0, 'old_proof_replays': 0,
        }
    return {'status': 'PASS_GENUINE_NATIVE_AND_EDGE_FULL_SAME_OBJECT_GATES',
            'modules': output, 'old_import_compiles': 0, 'old_proof_replays': 0}
