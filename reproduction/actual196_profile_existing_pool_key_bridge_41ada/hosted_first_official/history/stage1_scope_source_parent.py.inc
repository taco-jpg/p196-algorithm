def source_scope(plan):
    package = D / 'original_hosted_compile_source'
    original_plan = package / 'plan.json'
    guard_path = package / 'require_actual_dependencies.py'
    need(sha(original_plan) == '2ba7a3e94d8b96fd10eff467b5b31d1e749ed55fbbadae26c307e8f2391d6504' and
         sha(guard_path) == '4c75778a2ff75f844241d827b14af4ad35bf364eda54d56c059cd1fad6da6171',
         'Exact accepted original dependency guard and original compile plan')
    original = json.loads(original_plan.read_bytes())
    spec = importlib.util.spec_from_file_location('accepted_stage1_dependencies', guard_path)
    need(spec is not None and spec.loader is not None, 'Exact metadata guard loader')
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    accepted = guard.require_dependencies(package, original)
    need(accepted['status'] == 'PASS_ACTUAL_CERTIFICATE_STAGE0_FULL_BINDING' and
         accepted['accepted_dependency_modules'] == 87 and accepted['complete_target_closure'] == 88 and
         accepted['protected_paths'] == 2760 and
         accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] ==
         accepted['stage0_source_recompiles'] == accepted['stage0_official_replays'] ==
         accepted['original_intake_calls'] == 0,
         'Already accepted stage0 proof is checked as metadata only')
    pp, ip = D / 'harness/endpoint_plan.json', D / 'harness/import_inventory.json'
    inputs_path = D / 'harness/execution_inputs.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(inputs_path) == '2451748224b9b8a17a21596d3fd3256a517bd2acbbb9654380ca75634d785809',
         'Exact original endpoint inventory and input bytes')
    endpoint, inventory, inputs = (json.loads(p.read_bytes()) for p in (pp, ip, inputs_path))
    module = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCheckedNumericCharacterization'
    need(plan['schema'] == 'p196-profile-checked-numeric-characterization-first-official-plan-v1' and
         plan['source_packet_commit'] == 'fd5d91d7bcbf5c71ca1b3ce8404abb2dacc17e0e' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_profile_checked_numeric_characterization_41ada/hosted_first_compile' and
         plan['source_endpoint_plan_sha256'] == plan['published_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['import_inventory_sha256'] == INVENTORY_SHA and
         plan['module_count'] == plan['endpoint_count'] == 1 and len(plan['modules']) == 1,
         'One exact first same-object official target')
    row = plan['modules'][0]
    need(row['name'] == 'ProfileCheckedNumericCharacterization' and row['module'] == endpoint['module'] == module and
         endpoint['module_count'] == endpoint['endpoint_count'] == 1 and len(endpoint['endpoints']) == 1 and
         row['namespace'] == endpoint['namespace'] == 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric.CheckedCharacterization' and
         row['endpoints'] == [entry['name'] for entry in endpoint['endpoints']] ==
         ['direct_rows_exact_iff_checked_numeric_clauses'] and
         [row['namespace'] + '.' + name for name in row['endpoints']] ==
         [entry['qualified_name'] for entry in endpoint['endpoints']] and
         row['source_sha256'] == endpoint['source_sha256'] == 'd14839a1c529d46013be4b88906168817ccdeca73291a308c0f990feab91ced2' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['object_sha256'] == '4767f618250ec3a03c0869ed3c57f1f834467805f87ea08c4de92080c2c35c90' and row['object_bytes'] == 59320 and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA,
         'Exact compiled source object and single endpoint')
    pins = accepted['accepted_module_pins']
    need(inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and
         inventory['source_bytes'] == 3644 and inventory['accepted_dependency_modules'] == 87 and
         inventory['prospective_total_module_closure'] == 88 and len(inventory['modules']) == 87 and
         inventory['direct_imports'] == inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactCertificateCompleteness'] and
         len(pins) == 87 and plan['accepted_module_pins'] == pins,
         'Exact accepted import graph from the original guarded compile')
    closure = dict(pins)
    closure[module] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(plan['closures'] == {'ProfileCheckedNumericCharacterization': closure} and len(closure) == 88 and
         plan['accepted_import_module_count'] == 87 and
         plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0 and
         plan['source_recompile'] is False,
         'Complete same-object closure without any accepted dependency replay')
    compiled_path = ROOT / row['compile_receipt']
    need(sha(compiled_path) == '0820ed94a2bb89307b8b0901bb8d5c05175db200916b148e65fe2c74a7db15fa' == row['compile_receipt_sha256'],
         'Exact genuine original compile receipt')
    compiled = json.loads(compiled_path.read_bytes())
    protected = {entry['path']: entry['sha256'] for entry in inputs['protected_files']}
    need(len(protected) == len(inputs['protected_files']) == 2760 and
         len(compiled['protected_inputs_before']) == 2761 and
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
    need(len(existing) == 174, 'All accepted source and object files')
    return {'protected_existing_files': existing}
