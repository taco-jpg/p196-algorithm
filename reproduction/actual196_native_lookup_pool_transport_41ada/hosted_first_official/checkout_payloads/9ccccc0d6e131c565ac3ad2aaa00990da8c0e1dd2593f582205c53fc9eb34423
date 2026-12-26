def source_scope(plan):
    package = D / 'original_hosted_compile_source'
    original_plan = package / 'plan.json'
    guard_path = package / 'require_actual_dependencies.py'
    need(sha(original_plan) == 'b88adcc8f21f233fc1cad4e892068e0a7c5d2e2e71e8d5301712224bc342c19b' and
         sha(guard_path) == '6d2e7277f7428a711c8f91e4f27df0aa989a810648e02d1b2e46ce51ef42dec0',
         'Exact accepted original dependency guard and original compile plan')
    original = json.loads(original_plan.read_bytes())
    spec = importlib.util.spec_from_file_location('accepted_native_lookup_pool_transport_dependencies', guard_path)
    need(spec is not None and spec.loader is not None, 'Exact metadata guard loader')
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    accepted = guard.require_dependencies(package, original)
    need(accepted['status'] == 'PASS_EXACT_ACCEPTED_LOOKUP_FULL_IMPORT_BINDING' and
         accepted['accepted_dependency_modules'] == 32 and accepted['complete_target_closure'] == 33 and
         accepted['protected_paths'] == 86 and
         accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] ==
         accepted['restoration_calls'] == 0 and accepted['native_enablement'] is False,
         'Accepted PoolTransport dependency closure is checked as metadata only')
    pp, ip = D / 'harness/endpoint_plan.json', D / 'harness/import_inventory.json'
    inputs_path = D / 'harness/execution_inputs.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(inputs_path) == '8fbd194f7144745f5eb92b2c9059a12cd5c6633ea87146c36aa8087e95fa57cd',
         'Exact original endpoint inventory and input bytes')
    endpoint, inventory, inputs = (json.loads(p.read_bytes()) for p in (pp, ip, inputs_path))
    module = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupPoolTransport'
    need(plan['schema'] == 'p196-native-lookup-pool-transport-first-official-plan-v1' and
         plan['source_packet_commit'] == '554196349626211149060ca0abae6de022fc4bea' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_native_lookup_pool_transport_41ada/hosted_first_compile' and
         plan['source_endpoint_plan_sha256'] == plan['published_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['import_inventory_sha256'] == INVENTORY_SHA and
         plan['module_count'] == 1 and plan['endpoint_count'] == 4 and len(plan['modules']) == 1,
         'One exact first same-object official target')
    row = plan['modules'][0]
    need(row['name'] == 'NativeLookupPoolTransport' and row['module'] == endpoint['module'] == module and
         endpoint['new_module_count'] == 1 and endpoint['endpoint_count'] == 4 and len(endpoint['endpoints']) == 4 and
         row['namespace'] == 'Agent104.DFASafety.NativeCNF.NativeLookupPoolTransport' and
         row['endpoints'] == ["checkCapture_pool_congr","checked_prefix_capture_transport","checked_acceptance_capture_transport","checked_acceptance_same_assignment_transport"] and
         [row['namespace'] + '.' + name for name in row['endpoints']] ==
         endpoint['endpoints'] and
         row['source_sha256'] == endpoint['source_sha256'] == 'bbc2646384a63fa6433809b657691551a3b56ae4129c95e294178b0d5dc59959' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['object_sha256'] == '4a02d14ad7d4ba74058727fc88ee9137b5ff53bdeb6bfbf97da23bd03689e4f4' and row['object_bytes'] == 241712 and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA,
         'Exact compiled source object and four endpoints')
    pins = accepted['accepted_module_pins']
    need(inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and
         inventory['source_bytes'] == 6763 and inventory['accepted_dependency_modules'] == 32 and
         inventory['prospective_total_module_closure'] == 33 and len(inventory['modules']) == 32 and
         inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture'] and
         len(pins) == 32 and plan['accepted_module_pins'] == pins,
         'Exact accepted import graph from the original guarded compile')
    closure = dict(pins)
    closure[module] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(plan['closures'] == {'NativeLookupPoolTransport': closure} and len(closure) == 33 and
         plan['accepted_import_module_count'] == 32 and
         plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0 and
         plan['source_recompile'] is False,
         'Complete same-object closure without any accepted dependency replay')
    compiled_path = ROOT / row['compile_receipt']
    need(sha(compiled_path) == '9687b1b9bf2f420ff84daa2191f43be545b31b1740912e9448c3a55339507916' == row['compile_receipt_sha256'],
         'Exact genuine original compile receipt')
    compiled = json.loads(compiled_path.read_bytes())
    protected = {entry['path']: entry['sha256'] for entry in inputs['protected_files']}
    need(len(protected) == len(inputs['protected_files']) == 86 and
         len(compiled['protected_inputs_before']) == 87 and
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
    need(len(existing) == 64, 'All accepted source and object files')
    return {'protected_existing_files': existing}
