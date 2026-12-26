def source_scope(plan):
    package = D / 'original_hosted_compile_source'
    original_plan = package / 'plan.json'
    guard_path = package / 'require_actual_dependencies.py'
    need(sha(original_plan) == 'e2a154c696494dff70ef1985924e804158ca0aa287b2f3065f8f5693b40882ab' and
         sha(guard_path) == '99b9f59941a2d2fcdeb0dc16370ff1cdaeb874814e40f602edba972121ae7492',
         'Exact accepted original dependency guard and original compile plan')
    original = json.loads(original_plan.read_bytes())
    spec = importlib.util.spec_from_file_location('accepted_original_numeric_extension_dependencies', guard_path)
    need(spec is not None and spec.loader is not None, 'Exact metadata guard loader')
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    accepted = guard.require_dependencies(package, original)
    need(accepted['status'] == 'PASS_ACTUAL_NATIVE_NUMERIC_BINDING' and
         accepted['accepted_dependency_modules'] == 92 and accepted['complete_target_closure'] == 93 and
         accepted['protected_paths'] == 3968 and
         accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] == 0,
         'Already accepted NativeWitness and Numeric proofs are checked as metadata only')
    pp, ip = D / 'harness/endpoint_plan.json', D / 'harness/import_inventory.json'
    inputs_path = D / 'harness/execution_inputs.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(inputs_path) == '636135009174e2102a5442f691134ce73220aafedc25429dc3fbbd76fd5589bb',
         'Exact original endpoint inventory and input bytes')
    endpoint, inventory, inputs = (json.loads(p.read_bytes()) for p in (pp, ip, inputs_path))
    module = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOriginalNumericExtension'
    need(plan['schema'] == 'p196-profile-original-numeric-extension-first-official-plan-v1' and
         plan['source_packet_commit'] == 'b4e343b50efc5f5aebb46c6f604985a1163100ca' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_profile_original_numeric_extension_41ada/hosted_checkout_repair1_compile' and
         plan['source_endpoint_plan_sha256'] == plan['published_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['import_inventory_sha256'] == INVENTORY_SHA and
         plan['module_count'] == plan['endpoint_count'] == 1 and len(plan['modules']) == 1,
         'One exact first same-object official target')
    row = plan['modules'][0]
    need(row['name'] == 'ProfileOriginalNumericExtension' and row['module'] == endpoint['module'] == module and
         endpoint['module_count'] == endpoint['endpoint_count'] == 1 and len(endpoint['endpoints']) == 1 and
         row['namespace'] == endpoint['namespace'] == 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CompactNativeWitness.NumericExtension' and
         row['endpoints'] == endpoint['endpoints'] ==
         ['original_invariant_has_checked_numeric_extension'] and
         [row['namespace'] + '.' + name for name in row['endpoints']] ==
         endpoint['qualified_endpoints'] and
         row['source_sha256'] == endpoint['source_sha256'] == '1e7f4e9d3bf0e0b5a7ab1c008f12f6371c206ed66722a0fd321e25fc7637304f' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['object_sha256'] == '3e8720b4dc72b27268fb1f1a84f58de6f9ccbfdc0825efc4b4167de6626ab87c' and row['object_bytes'] == 324648 and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA,
         'Exact compiled source object and single endpoint')
    pins = accepted['accepted_module_pins']
    need(inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and
         inventory['source_bytes'] == 6994 and inventory['accepted_dependency_modules'] == 92 and
         inventory['prospective_total_module_closure'] == 93 and len(inventory['modules']) == 92 and
         inventory['direct_imports'] == inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNativeWitness',
          'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'] and
         len(pins) == 92 and plan['accepted_module_pins'] == pins,
         'Exact accepted import graph from the original guarded compile')
    closure = dict(pins)
    closure[module] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(plan['closures'] == {'ProfileOriginalNumericExtension': closure} and len(closure) == 93 and
         plan['accepted_import_module_count'] == 92 and
         plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0 and
         plan['source_recompile'] is False,
         'Complete same-object closure without any accepted dependency replay')
    compiled_path = ROOT / row['compile_receipt']
    need(sha(compiled_path) == '888bf318c42b2b285a1dbcf3ae47a15a6444ad0ed23b9da927841d871c658c1b' == row['compile_receipt_sha256'],
         'Exact genuine original compile receipt')
    compiled = json.loads(compiled_path.read_bytes())
    protected = {entry['path']: entry['sha256'] for entry in inputs['protected_files']}
    need(len(protected) == len(inputs['protected_files']) == 3968 and
         len(compiled['protected_inputs_before']) == 3969 and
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
    need(len(existing) == 184, 'All accepted source and object files')
    return {'protected_existing_files': existing}
