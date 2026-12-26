def source_scope(plan):
    package = D / 'original_hosted_compile_source'
    original_plan = package / 'plan.json'
    guard_path = package / 'require_actual_dependencies.py'
    need(sha(original_plan) == '6e96f6b87d91081de2e94a089f1fe0b3607ce64bc955678f7f01d5b1ec9540c0' and
         sha(guard_path) == '6b7ab51d71479da8d1bb2a0d5b3b654dca2c10def960a7752f698c3f0824097d',
         'Exact accepted original dependency guard and original compile plan')
    original = json.loads(original_plan.read_bytes())
    spec = importlib.util.spec_from_file_location('accepted_native_edge_dependencies', guard_path)
    need(spec is not None and spec.loader is not None, 'Exact metadata guard loader')
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    accepted = guard.require_dependencies(package, original)
    need(accepted['status'] == 'PASS_EXACT_ACCEPTED_BASE_AND_PREFIX_FULL_IMPORT_BINDING' and
         accepted['accepted_dependency_modules'] == 31 and accepted['complete_target_closure'] == 32 and
         accepted['protected_paths'] == 81 and
         accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] ==
         accepted['restoration_calls'] == 0 and accepted['native_enablement'] is False,
         'Accepted Edge dependency closure is checked as metadata only')
    pp, ip = D / 'harness/endpoint_plan.json', D / 'harness/import_inventory.json'
    inputs_path = D / 'harness/execution_inputs.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(inputs_path) == 'bb29568c2d0932573ba60035ff0dad5b98a8e9c3adb44fc0e7189156c2316c4d',
         'Exact original endpoint inventory and input bytes')
    endpoint, inventory, inputs = (json.loads(p.read_bytes()) for p in (pp, ip, inputs_path))
    module = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.EdgeAcceptanceContinuation'
    need(plan['schema'] == 'p196-native-edge-acceptance-continuation-first-official-plan-v1' and
         plan['source_packet_commit'] == '6e8078620146679bde115161d99f9a18a11d9b96' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_native_edge_acceptance_continuation_41ada/hosted_first_compile' and
         plan['source_endpoint_plan_sha256'] == plan['published_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['import_inventory_sha256'] == INVENTORY_SHA and
         plan['module_count'] == 1 and plan['endpoint_count'] == 4 and len(plan['modules']) == 1,
         'One exact first same-object official target')
    row = plan['modules'][0]
    need(row['name'] == 'EdgeAcceptanceContinuation' and row['module'] == endpoint['module'] == module and
         endpoint['new_module_count'] == 1 and endpoint['endpoint_count'] == 4 and len(endpoint['endpoints']) == 4 and
         row['namespace'] == 'Agent104.DFASafety.NativeCNF.EdgeAcceptanceContinuation' and
         row['endpoints'] == ["acceptance_cache_reuse","edge_delta_relabel","checked_edge_preserves_same_assignment","checked_edge_trace_preserves_same_assignment"] and
         [row['namespace'] + '.' + name for name in row['endpoints']] ==
         endpoint['endpoints'] and
         row['source_sha256'] == endpoint['source_sha256'] == 'e1aee1a846b632797a150ec52a7b2bfb8c79fbd5ad8e2c9cf1e89e14c3a2f362' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['object_sha256'] == '007d9372d311223e31f388d8037fee849105a6b2e3e6f85ce4f11cc47dafdcba' and row['object_bytes'] == 545280 and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA,
         'Exact compiled source object and four endpoints')
    pins = accepted['accepted_module_pins']
    need(inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and
         inventory['source_bytes'] == 14846 and inventory['accepted_dependency_modules'] == 31 and
         inventory['prospective_total_module_closure'] == 32 and len(inventory['modules']) == 31 and
         inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.NativeEncodingCompleteness.PrefixAcceptanceContinuation'] and
         len(pins) == 31 and plan['accepted_module_pins'] == pins,
         'Exact accepted import graph from the original guarded compile')
    closure = dict(pins)
    closure[module] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(plan['closures'] == {'EdgeAcceptanceContinuation': closure} and len(closure) == 32 and
         plan['accepted_import_module_count'] == 31 and
         plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0 and
         plan['source_recompile'] is False,
         'Complete same-object closure without any accepted dependency replay')
    compiled_path = ROOT / row['compile_receipt']
    need(sha(compiled_path) == '7864721bbcb9e6f8d77fe4ca0d506e8631a6d07f24bcfccff92f4a3bf4228321' == row['compile_receipt_sha256'],
         'Exact genuine original compile receipt')
    compiled = json.loads(compiled_path.read_bytes())
    protected = {entry['path']: entry['sha256'] for entry in inputs['protected_files']}
    need(len(protected) == len(inputs['protected_files']) == 81 and
         len(compiled['protected_inputs_before']) == 82 and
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
    need(len(existing) == 62, 'All accepted source and object files')
    return {'protected_existing_files': existing}
