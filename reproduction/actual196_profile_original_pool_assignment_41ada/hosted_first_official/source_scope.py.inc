def source_scope(plan):
    package = D / 'original_hosted_compile_source'
    original_plan = package / 'plan.json'
    guard_path = package / 'require_actual_dependencies.py'
    need(sha(original_plan) == '2062e16e3ff670a561702605cdabc917313a614ed125a46b4a7036080d56b5bd' and
         sha(guard_path) == '64fef4cc7e03aecce103bcd8acb6b29b23f6482b8654b0cf73ca5a89ba53cc4f',
         'Exact accepted original dependency guard and original compile plan')
    original = json.loads(original_plan.read_bytes())
    spec = importlib.util.spec_from_file_location('accepted_native_successor_dependencies', guard_path)
    need(spec is not None and spec.loader is not None, 'Exact metadata guard loader')
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    accepted = guard.require_dependencies(package, original)
    need(accepted['status'] == 'PASS_ACTUAL_EXISTING_POOL_AND_NATIVE_CNF_BINDING' and
         accepted['accepted_dependency_modules'] == 89 and accepted['complete_target_closure'] == 90 and
         accepted['protected_paths'] == 2853 and
         accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] ==
         accepted['existing_pool_source_recompiles'] == accepted['existing_pool_official_replays'] ==
         accepted['native_cnf_proof_replays'] == accepted['original_intake_calls'] == 0,
         'Accepted ExistingPool and NativeCNF union is checked as metadata only')
    pp, ip = D / 'harness/endpoint_plan.json', D / 'harness/import_inventory.json'
    inputs_path = D / 'harness/execution_inputs.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(inputs_path) == '3d8bc212e567ffb670703e7987c3d96c4b3ebe3f49e670aedf38681280d518e0',
         'Exact original endpoint inventory and input bytes')
    endpoint, inventory, inputs = (json.loads(p.read_bytes()) for p in (pp, ip, inputs_path))
    module = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOriginalPoolAssignment'
    need(plan['schema'] == 'p196-profile-original-pool-assignment-first-official-plan-v1' and
         plan['source_packet_commit'] == '69fefb2506bcd12871b6c31411bb77f4ba9cc3dd' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_profile_original_pool_assignment_41ada/hosted_first_compile' and
         plan['source_endpoint_plan_sha256'] == plan['published_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['import_inventory_sha256'] == INVENTORY_SHA and
         plan['module_count'] == 1 and plan['endpoint_count'] == 2 and len(plan['modules']) == 1,
         'One exact first same-object official target')
    row = plan['modules'][0]
    need(row['name'] == 'ProfileOriginalPoolAssignment' and row['module'] == endpoint['module'] == module and
         endpoint['module_count'] == 1 and endpoint['endpoint_count'] == 2 and len(endpoint['qualified_endpoints']) == 2 and
         row['namespace'] == 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.ExistingPool.OriginalAssignment' and
         row['endpoints'] == ["original_assignment_interprets_pool","direct_rows_original_cnf_and_checked_cuts"] and
         [row['namespace'] + '.' + name for name in row['endpoints']] ==
         endpoint['qualified_endpoints'] and
         row['source_sha256'] == endpoint['source_sha256'] == 'ba68556396cafdc1f32da8734ca113b3ccb386b75e1b2e79623cc5bc77aa8599' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['object_sha256'] == '0b7a649f88a6517c0b5943bcb821255d8d18eac646c738a19275f58bd8218bbe' and row['object_bytes'] == 190568 and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA,
         'Exact compiled source object and two endpoints')
    pins = accepted['accepted_module_pins']
    need(inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and
         inventory['source_bytes'] == 7758 and inventory['accepted_dependency_modules'] == 89 and
         inventory['prospective_total_module_closure'] == 90 and len(inventory['modules']) == 89 and
         inventory['direct_p196_imports'] ==
         ["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileExistingPoolKeyBridge","P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules"] and
         len(pins) == 89 and plan['accepted_module_pins'] == pins,
         'Exact accepted import graph from the original guarded compile')
    closure = dict(pins)
    closure[module] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(plan['closures'] == {'ProfileOriginalPoolAssignment': closure} and len(closure) == 90 and
         plan['accepted_import_module_count'] == 89 and
         plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0 and
         plan['source_recompile'] is False,
         'Complete same-object closure without any accepted dependency replay')
    compiled_path = ROOT / row['compile_receipt']
    need(sha(compiled_path) == '71232e41e0f529b4684cfceaca2e9fe34f0267adc230a933461c71de0f6fde08' == row['compile_receipt_sha256'],
         'Exact genuine original compile receipt')
    compiled = json.loads(compiled_path.read_bytes())
    protected = {entry['path']: entry['sha256'] for entry in inputs['protected_files']}
    need(len(protected) == len(inputs['protected_files']) == 2853 and
         len(compiled['protected_inputs_before']) == 2854 and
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
    need(len(existing) == 178, 'All accepted source and object files')
    return {'protected_existing_files': existing}
