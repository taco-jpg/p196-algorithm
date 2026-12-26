def source_scope(plan):
    package = D / 'original_hosted_compile_source'
    original_plan = package / 'plan.json'
    guard_path = package / 'require_actual_dependencies.py'
    need(sha(original_plan) == '96d1ad9483cf86d6f982621c456121ad3d54e0f1730551786483b2bbc514e991' and
         sha(guard_path) == '32666a51fb6929577ab625ec17d1037d9edfe12f6da9ed68aec4f59a15249f15',
         'Exact accepted original dependency guard and original compile plan')
    original = json.loads(original_plan.read_bytes())
    spec = importlib.util.spec_from_file_location('accepted_native_bridge_dependencies', guard_path)
    need(spec is not None and spec.loader is not None, 'Exact metadata guard loader')
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    accepted = guard.require_dependencies(package, original)
    need(accepted['status'] == 'PASS_EXACT_ACCEPTED_BASE_PREFIX_NATIVE_EDGE_FULL_IMPORT_BINDING' and
         accepted['accepted_dependency_modules'] == 33 and accepted['complete_target_closure'] == 34 and
         accepted['protected_paths'] == 93 and
         accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] ==
         accepted['restoration_calls'] == 0 and accepted['native_enablement'] is False,
         'Accepted Bridge dependency closure is checked as metadata only')
    pp, ip = D / 'harness/endpoint_plan.json', D / 'harness/import_inventory.json'
    inputs_path = D / 'harness/execution_inputs.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(inputs_path) == '5382425e39f36f0c212cea5c259c493cc44cb0584c66cef487586d03825ae6bf',
         'Exact original endpoint inventory and input bytes')
    endpoint, inventory, inputs = (json.loads(p.read_bytes()) for p in (pp, ip, inputs_path))
    module = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeEdgeAdmissionBridge'
    need(plan['schema'] == 'p196-native-edge-admission-bridge-first-official-plan-v1' and
         plan['source_packet_commit'] == 'f12df07cf271e2f09630854a4d4c6c79f53a3f0d' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_native_edge_admission_bridge_41ada/hosted_first_compile' and
         plan['source_endpoint_plan_sha256'] == plan['published_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['import_inventory_sha256'] == INVENTORY_SHA and
         plan['module_count'] == 1 and plan['endpoint_count'] == 3 and len(plan['modules']) == 1,
         'One exact first same-object official target')
    row = plan['modules'][0]
    need(row['name'] == 'NativeEdgeAdmissionBridge' and row['module'] == endpoint['module'] == module and
         endpoint['module_count'] == 1 and endpoint['endpoint_count'] == 3 and len(endpoint['endpoints']) == 3 and
         row['namespace'] == 'Agent104.DFASafety.NativeCNF.NativeEdgeAdmissionBridge' and
         row['endpoints'] == ["request_native_word","native_edge_admission","checked_native_trace_preserves_same_assignment"] and
         [row['namespace'] + '.' + name for name in row['endpoints']] ==
         endpoint['qualified_endpoints'] and row['endpoints'] == endpoint['endpoints'] and
         row['source_sha256'] == endpoint['source_sha256'] == '34d3f540a9a5ad1477dd714d1ae473f03b0a38451f53cebc3c947564564c57c5' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['object_sha256'] == '063cc7519188e95d6df1cc2d6443a2f551651157901aaef134e21901880ac675' and row['object_bytes'] == 122440 and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA,
         'Exact compiled source object and three endpoints')
    pins = accepted['accepted_module_pins']
    need(inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and
         inventory['source_bytes'] == 6624 and inventory['accepted_dependency_modules'] == 33 and
         inventory['prospective_total_module_closure'] == 34 and len(inventory['modules']) == 33 and
         inventory['direct_p196_imports'] ==
         ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.EdgeAcceptanceContinuation","P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSuccessorNormalization"] and
         len(pins) == 33 and plan['accepted_module_pins'] == pins,
         'Exact accepted import graph from the original guarded compile')
    closure = dict(pins)
    closure[module] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(plan['closures'] == {'NativeEdgeAdmissionBridge': closure} and len(closure) == 34 and
         plan['accepted_import_module_count'] == 33 and
         plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0 and
         plan['source_recompile'] is False,
         'Complete same-object closure without any accepted dependency replay')
    compiled_path = ROOT / row['compile_receipt']
    need(sha(compiled_path) == '47a005c88e83f478537f5045c2f11aad29f36867bdaf0ac10d8b7e4886ff1910' == row['compile_receipt_sha256'],
         'Exact genuine original compile receipt')
    compiled = json.loads(compiled_path.read_bytes())
    protected = {entry['path']: entry['sha256'] for entry in inputs['protected_files']}
    need(len(protected) == len(inputs['protected_files']) == 93 and
         len(compiled['protected_inputs_before']) == 94 and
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
    need(len(existing) == 66, 'All accepted source and object files')
    return {'protected_existing_files': existing}
