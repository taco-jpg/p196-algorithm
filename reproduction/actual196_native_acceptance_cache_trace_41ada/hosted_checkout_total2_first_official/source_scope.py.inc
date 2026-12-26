def source_scope(plan):
    package = D / 'original_hosted_compile_source'
    original_plan = package / 'plan.json'
    guard_path = package / 'require_actual_dependencies.py'
    need(sha(original_plan) == 'e7c7ef5a3c72d1aa09eb2b8a2fe8cb0e8b98be7c8a96c3a093303a3be16a33f4' and
         sha(guard_path) == '0fd80992048a88eb13d0b750aabdaecdf66528fc5096ed111a436efbbf18b7d6',
         'Exact accepted original dependency guard and original compile plan')
    original = json.loads(original_plan.read_bytes())
    spec = importlib.util.spec_from_file_location('accepted_native_acceptance_cache_trace_dependencies', guard_path)
    need(spec is not None and spec.loader is not None, 'Exact metadata guard loader')
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    accepted = guard.require_dependencies(package, original)
    need(accepted['status'] == 'PASS_EXACT_CURRENT_CACHE_TRACE_FULL_IMPORT_BINDING' and
         accepted['accepted_dependency_modules'] == 34 and accepted['complete_target_closure'] == 35 and
         accepted['protected_paths'] == 90 and
         accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] == 0 and
         accepted['four_parent_FULL_objects_bound'] is True and
         accepted['original_physical_import_paths'] == 68,
         'Accepted CacheTrace dependency closure is checked as metadata only')
    pp, ip = D / 'harness/endpoint_plan.json', D / 'harness/import_inventory.json'
    inputs_path = D / 'harness/execution_inputs.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(inputs_path) == 'ac69ca8908184dca14704453e16efa5daf2b82dcfef33f924adbbc6116622ed6',
         'Exact original endpoint inventory and input bytes')
    endpoint, inventory, inputs = (json.loads(p.read_bytes()) for p in (pp, ip, inputs_path))
    module = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace'
    need(plan['schema'] == 'p196-native-acceptance-cache-trace-checkout-total2-first-official-plan-v1' and
         plan['source_packet_commit'] == '027331c837f615ae0e3639a816982193b4d8230d' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_native_acceptance_cache_trace_41ada/elaboration_repair1_compile' and
         plan['source_endpoint_plan_sha256'] == plan['published_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['import_inventory_sha256'] == INVENTORY_SHA and
         plan['module_count'] == 1 and plan['endpoint_count'] == 4 and len(plan['modules']) == 1,
         'One exact first same-object official target')
    row = plan['modules'][0]
    need(row['name'] == 'NativeAcceptanceCacheTrace' and row['module'] == endpoint['module'] == module and
         endpoint['new_module_count'] == 1 and endpoint['endpoint_count'] == 4 and len(endpoint['endpoints']) == 4 and
         row['namespace'] == 'Agent104.DFASafety.NativeCNF.NativeAcceptanceCacheTrace' and
         row['endpoints'] == ["checked_acceptance_cache_call","checked_edge_cache_call","checked_cache_trace_exact","checked_cache_trace_preserves_same_assignment"] and
         [row['namespace'] + '.' + name for name in row['endpoints']] ==
         endpoint['endpoints'] and
         row['source_sha256'] == endpoint['source_sha256'] == 'aa5bd3cb33f0d76e14697706fe5b1be9377ad5b063e15b23e34928fc36cd0964' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['object_sha256'] == '542e5237d20a48346dce90cb31333c62d3d941a8e0c0fb787c6c154d8a9aa02d' and row['object_bytes'] == 652088 and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA,
         'Exact compiled source object and four endpoints')
    pins = accepted['accepted_module_pins']
    need(inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and
         inventory['source_bytes'] == 19540 and inventory['accepted_dependency_modules'] == 34 and
         inventory['prospective_total_module_closure'] == 35 and len(inventory['modules']) == 34 and
         inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeEdgeAdmissionBridge'] and
         len(pins) == 34 and plan['accepted_module_pins'] == pins,
         'Exact accepted import graph from the original guarded compile')
    closure = dict(pins)
    closure[module] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(plan['closures'] == {'NativeAcceptanceCacheTrace': closure} and len(closure) == 35 and
         plan['accepted_import_module_count'] == 34 and
         plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0 and
         plan['source_recompile'] is False,
         'Complete same-object closure without any accepted dependency replay')
    compiled_path = ROOT / row['compile_receipt']
    need(sha(compiled_path) == '1366659fe02a6bea80d8735df55f1918197794c8ac6c9640078b2907f4225940' == row['compile_receipt_sha256'],
         'Exact genuine original compile receipt')
    compiled = json.loads(compiled_path.read_bytes())
    protected = {entry['path']: entry['sha256'] for entry in inputs['protected_files']}
    need(len(protected) == len(inputs['protected_files']) == 90 and
         len(compiled['protected_inputs_before']) == 91 and
         compiled['protected_inputs_before'] == compiled['protected_inputs_after'] and
         compiled['protected_inputs_unchanged'] is True,
         'All original compile protections remain exact')
    protected[str(ROOT / row['source'])] = row['source_sha256']
    need(protected == compiled['protected_inputs_before'], 'Exact original inputs plus sole target source')
    for name, pin in protected.items():
        path = pathlib.Path(name)
        need(path.is_absolute() and path.is_relative_to(ROOT) and '..' not in path.parts,
             'Original protection remains within the owned workspace')
        relative = str(path.relative_to(ROOT))
        need(relative in plan['files'] and plan['files'][relative]['sha256'] == pin,
             'Every original compile protection is retained in the official plan')
    existing = []
    for entry in inventory['modules']:
        need(pins[entry['module']] == {'source': entry['source_sha256'], 'object': entry['object_sha256']},
             'Every accepted import pair is unchanged')
        existing += [
            {'path': str(ROOT / entry['source']), 'sha256': entry['source_sha256'], 'bytes': entry['source_bytes']},
            {'path': str(ROOT / entry['object']), 'sha256': entry['object_sha256'], 'bytes': entry['object_bytes']}]
    need(len(existing) == 68, 'All accepted source and object files')
    return {'protected_existing_files': existing}
