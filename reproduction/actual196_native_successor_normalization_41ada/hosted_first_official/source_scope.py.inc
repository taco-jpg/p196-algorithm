def source_scope(plan):
    package = D / 'original_hosted_compile_source'
    original_plan = package / 'plan.json'
    guard_path = package / 'require_actual_dependencies.py'
    need(sha(original_plan) == 'ed1bb12f219d0e3c42475dac8d82f63eb47fd34d657e0b24237bc672f13ba87c' and
         sha(guard_path) == '11304fd7f979f73d30b3d1d277cc409aa719749feec92026c314bf7b0cc91e05',
         'Exact accepted original dependency guard and original compile plan')
    original = json.loads(original_plan.read_bytes())
    spec = importlib.util.spec_from_file_location('accepted_native_successor_dependencies', guard_path)
    need(spec is not None and spec.loader is not None, 'Exact metadata guard loader')
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    accepted = guard.require_dependencies(package, original)
    need(accepted['status'] == 'PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING' and
         accepted['accepted_dependency_modules'] == 13 and accepted['complete_target_closure'] == 14 and
         accepted['protected_paths'] == 39 and
         accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] ==
         accepted['restoration_calls'] == 0 and accepted['native_enablement'] is False,
         'Accepted Core closure is checked as metadata only')
    pp, ip = D / 'harness/endpoint_plan.json', D / 'harness/import_inventory.json'
    inputs_path = D / 'harness/execution_inputs.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(inputs_path) == '5e3ab75eece32ee84ea188e4b070f08709f3e8749bcf5cc3b8fc5f9e6324e5d1',
         'Exact original endpoint inventory and input bytes')
    endpoint, inventory, inputs = (json.loads(p.read_bytes()) for p in (pp, ip, inputs_path))
    module = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSuccessorNormalization'
    need(plan['schema'] == 'p196-native-successor-normalization-first-official-plan-v1' and
         plan['source_packet_commit'] == 'a2dcfdab4c909c84086de9d62e00311bdefa2452' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_native_successor_normalization_41ada/hosted_first_compile' and
         plan['source_endpoint_plan_sha256'] == plan['published_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['import_inventory_sha256'] == INVENTORY_SHA and
         plan['module_count'] == 1 and plan['endpoint_count'] == 3 and len(plan['modules']) == 1,
         'One exact first same-object official target')
    row = plan['modules'][0]
    need(row['name'] == 'NativeSuccessorNormalization' and row['module'] == endpoint['module'] == module and
         endpoint['new_module_count'] == 1 and endpoint['endpoint_count'] == 3 and len(endpoint['endpoints']) == 3 and
         row['namespace'] == 'Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization' and
         row['endpoints'] == ["valid_fold_ready","successor_fold_eq_stepWord","native_edge_admitted"] and
         [row['namespace'] + '.' + name for name in row['endpoints']] ==
         endpoint['endpoints'] and
         row['source_sha256'] == endpoint['source_sha256'] == 'd3152b390823732daa0df3232eaea02072d2ce31205e9f79b8aa0ab6a7865c77' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['object_sha256'] == '10ab77bd8afae8c4993ee4101f249049873ef00388228438eca3665ac543e54a' and row['object_bytes'] == 715280 and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA,
         'Exact compiled source object and three endpoints')
    pins = accepted['accepted_module_pins']
    need(inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and
         inventory['source_bytes'] == 14005 and inventory['accepted_dependency_modules'] == 13 and
         inventory['prospective_total_module_closure'] == 14 and len(inventory['modules']) == 13 and
         inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'] and
         len(pins) == 13 and plan['accepted_module_pins'] == pins,
         'Exact accepted import graph from the original guarded compile')
    closure = dict(pins)
    closure[module] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(plan['closures'] == {'NativeSuccessorNormalization': closure} and len(closure) == 14 and
         plan['accepted_import_module_count'] == 13 and
         plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0 and
         plan['source_recompile'] is False,
         'Complete same-object closure without any accepted dependency replay')
    compiled_path = ROOT / row['compile_receipt']
    need(sha(compiled_path) == 'afb90b5a7b1145c6cdf768874815c13e8e4fc595ff22b9e5c6e71ab7317c62c9' == row['compile_receipt_sha256'],
         'Exact genuine original compile receipt')
    compiled = json.loads(compiled_path.read_bytes())
    protected = {entry['path']: entry['sha256'] for entry in inputs['protected_files']}
    need(len(protected) == len(inputs['protected_files']) == 39 and
         len(compiled['protected_inputs_before']) == 40 and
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
    need(len(existing) == 26, 'All accepted source and object files')
    return {'protected_existing_files': existing}
