def source_scope(plan):
    package = D / 'original_hosted_compile_source'
    original_plan = package / 'plan.json'
    guard_path = package / 'require_actual_dependencies.py'
    need(sha(original_plan) == 'a16845309f771a4537a28e45476d4ca2ed13d48ecae0821eba7487630d7258f4' and
         sha(guard_path) == '551c1c7198097ebaab3254e234a9c8296f0f3cb0a5446a502d3b72a403c02343',
         'Exact accepted original dependency guard and original compile plan')
    original = json.loads(original_plan.read_bytes())
    spec = importlib.util.spec_from_file_location('accepted_native_signed_capture_dependencies', guard_path)
    need(spec is not None and spec.loader is not None, 'Exact metadata guard loader')
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    accepted = guard.require_dependencies(package, original)
    need(accepted['status'] == 'PASS_EXACT_ACCEPTED_NUMERIC_AND_LOOKUP_FULL_IMPORT_BINDING' and
         accepted['accepted_dependency_modules'] == 90 and accepted['complete_target_closure'] == 91 and
         accepted['protected_paths'] == 201 and
         accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] ==
         accepted['restoration_calls'] == 0 and accepted['native_enablement'] is False,
         'Accepted SignedCapture dependency closure is checked as metadata only')
    pp, ip = D / 'harness/endpoint_plan.json', D / 'harness/import_inventory.json'
    inputs_path = D / 'harness/execution_inputs.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(inputs_path) == 'f202c9c7d2dd9030d5b70ebebaaf4fa0a4a426ea63837e3f1207844dd9025fee',
         'Exact original endpoint inventory and input bytes')
    endpoint, inventory, inputs = (json.loads(p.read_bytes()) for p in (pp, ip, inputs_path))
    module = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSignedCaptureSemantics'
    need(plan['schema'] == 'p196-native-signed-capture-semantics-first-official-plan-v1' and
         plan['source_packet_commit'] == '92fc42afa1d09df11954765ca4ec20477a7737d7' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_native_signed_capture_semantics_41ada/hosted_first_compile' and
         plan['source_endpoint_plan_sha256'] == plan['published_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['import_inventory_sha256'] == INVENTORY_SHA and
         plan['module_count'] == 1 and plan['endpoint_count'] == 3 and len(plan['modules']) == 1,
         'One exact first same-object official target')
    row = plan['modules'][0]
    need(row['name'] == 'NativeSignedCaptureSemantics' and row['module'] == endpoint['module'] == module and
         endpoint['new_module_count'] == 1 and endpoint['endpoint_count'] == 3 and len(endpoint['endpoints']) == 3 and
         row['namespace'] == 'Agent104.DFASafety.NativeCNF.NativeSignedCaptureSemantics' and
         row['endpoints'] == ["checked_capture_nonzero","signed_cnf_sat_iff","checked_acceptance_preserves_same_signed_assignment"] and
         [row['namespace'] + '.' + name for name in row['endpoints']] ==
         endpoint['endpoints'] and
         row['source_sha256'] == endpoint['source_sha256'] == 'a8ef2b36534cb3f9dcccf454d4a49dc51536fd586d26ef116c3ba4a11b3855f4' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['object_sha256'] == 'c50daed1f70c5768fedd335943ef8d28de1fa3f81a16595a47ac0e99a73c9c3d' and row['object_bytes'] == 236440 and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA,
         'Exact compiled source object and three endpoints')
    pins = accepted['accepted_module_pins']
    need(inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and
         inventory['source_bytes'] == 13047 and inventory['accepted_dependency_modules'] == 90 and
         inventory['prospective_total_module_closure'] == 91 and len(inventory['modules']) == 90 and
         inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture',
          'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'] and
         len(pins) == 90 and plan['accepted_module_pins'] == pins,
         'Exact accepted import graph from the original guarded compile')
    closure = dict(pins)
    closure[module] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(plan['closures'] == {'NativeSignedCaptureSemantics': closure} and len(closure) == 91 and
         plan['accepted_import_module_count'] == 90 and
         plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0 and
         plan['source_recompile'] is False,
         'Complete same-object closure without any accepted dependency replay')
    compiled_path = ROOT / row['compile_receipt']
    need(sha(compiled_path) == '49ad190aeccf544576d75afefea84a6d158cdc0a7dd98e2e71e3f7910203d1d9' == row['compile_receipt_sha256'],
         'Exact genuine original compile receipt')
    compiled = json.loads(compiled_path.read_bytes())
    protected = {entry['path']: entry['sha256'] for entry in inputs['protected_files']}
    need(len(protected) == len(inputs['protected_files']) == 201 and
         len(compiled['protected_inputs_before']) == 202 and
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
    need(len(existing) == 180, 'All accepted source and object files')
    return {'protected_existing_files': existing}
