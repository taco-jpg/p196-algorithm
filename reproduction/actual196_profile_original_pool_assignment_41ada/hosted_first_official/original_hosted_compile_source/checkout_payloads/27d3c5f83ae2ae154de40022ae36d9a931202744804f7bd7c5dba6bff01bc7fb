def source_scope(plan):
    package = D / 'original_hosted_compile_source'
    original_plan = package / 'plan.json'
    guard_path = package / 'require_actual_dependencies.py'
    need(sha(original_plan) == 'e589a8d0e3d7e94f33fd1d8f5182547d74cb6f7fdd844afdc4b7a422ee1e69ac' and
         sha(guard_path) == 'c6863db4205016fffa71dadb09b410ae11efff57460cd34dce68ed3dab8b8dba',
         'Exact accepted original dependency guard and original compile plan')
    original = json.loads(original_plan.read_bytes())
    spec = importlib.util.spec_from_file_location('accepted_existing_pool_dependencies', guard_path)
    need(spec is not None and spec.loader is not None, 'Exact metadata guard loader')
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    accepted = guard.require_dependencies(package, original)
    need(accepted['status'] == 'PASS_ACTUAL_NUMERIC_BINDING' and
         accepted['accepted_dependency_modules'] == 86 and accepted['complete_target_closure'] == 87 and
         accepted['protected_paths'] == 2356 and
         accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] == 0,
         'Already accepted Numeric proof is checked as metadata only')
    pp, ip = D / 'harness/endpoint_plan.json', D / 'harness/import_inventory.json'
    inputs_path = D / 'harness/execution_inputs.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(inputs_path) == 'fb64b70fa9d87dfdabe959555015c5702ef7da808ec4792b466b0d88d19a5b5c',
         'Exact original endpoint inventory and input bytes')
    endpoint, inventory, inputs = (json.loads(p.read_bytes()) for p in (pp, ip, inputs_path))
    module = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileExistingPoolKeyBridge'
    need(plan['schema'] == 'p196-profile-existing-pool-key-bridge-first-official-plan-v1' and
         plan['source_packet_commit'] == '3da5882e22290c0a8278d1b65a940b43b4104375' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_profile_existing_pool_key_bridge_41ada/hosted_congruence_repair1_checkout_compile' and
         plan['source_endpoint_plan_sha256'] == plan['published_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['import_inventory_sha256'] == INVENTORY_SHA and
         plan['module_count'] == 1 and plan['endpoint_count'] == 3 and len(plan['modules']) == 1,
         'One exact first same-object official target')
    row = plan['modules'][0]
    need(row['name'] == 'ProfileExistingPoolKeyBridge' and row['module'] == endpoint['module'] == module and
         endpoint['module_count'] == 1 and endpoint['endpoint_count'] == 3 and len(endpoint['endpoints']) == 3 and
         row['namespace'] == endpoint['namespace'] == 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.ExistingPool' and
         row['endpoints'] == [name.rsplit('.', 1)[1] for name in endpoint['endpoints']] ==
         ['existing_pool_map', 'physical_clause_is_numeric', 'physical_clause_valid'] and
         [row['namespace'] + '.' + name for name in row['endpoints']] ==
         endpoint['endpoints'] and
         row['source_sha256'] == endpoint['source_sha256'] == '00408812c7e7188ae5c7e647e807d1832ec5cfb66cd2156473cd580a46505079' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['object_sha256'] == 'fbe1a6176d330c5952b6496569240f9df133abf099e298f4469bbcc0b3c9ebbd' and row['object_bytes'] == 508408 and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA,
         'Exact compiled source object and three endpoints')
    pins = accepted['accepted_module_pins']
    need(inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and
         inventory['source_bytes'] == 12160 and inventory['accepted_dependency_modules'] == 86 and
         inventory['prospective_total_module_closure'] == 87 and len(inventory['modules']) == 86 and
         inventory['direct_imports'] == inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'] and
         len(pins) == 86 and plan['accepted_module_pins'] == pins,
         'Exact accepted import graph from the original guarded compile')
    closure = dict(pins)
    closure[module] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(plan['closures'] == {'ProfileExistingPoolKeyBridge': closure} and len(closure) == 87 and
         plan['accepted_import_module_count'] == 86 and
         plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0 and
         plan['source_recompile'] is False,
         'Complete same-object closure without any accepted dependency replay')
    compiled_path = ROOT / row['compile_receipt']
    need(sha(compiled_path) == 'fe843383776608e79935ad67997eb6da7587f7892273b1e99b33525732eea76a' == row['compile_receipt_sha256'],
         'Exact genuine original compile receipt')
    compiled = json.loads(compiled_path.read_bytes())
    protected = {entry['path']: entry['sha256'] for entry in inputs['protected_files']}
    need(len(protected) == len(inputs['protected_files']) == 2356 and
         len(compiled['protected_inputs_before']) == 2357 and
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
    need(len(existing) == 172, 'All accepted source and object files')
    return {'protected_existing_files': existing}
