def source_scope(plan):
    package = D / 'original_hosted_compile_source'
    original_plan = package / 'plan.json'
    guard_path = package / 'require_actual_dependencies.py'
    need(sha(original_plan) == '54309a08745c07343dfe1438523b6ed80bd0c914923ee003ca969dcd95134d9a' and
         sha(guard_path) == '19b30ee0d2b8373fee6835df3760ca1c315d6f36661611dbe1d1ba598b689da5',
         'Exact accepted original dependency guard and original compile plan')
    original = json.loads(original_plan.read_bytes())
    spec = importlib.util.spec_from_file_location('accepted_constructor_dependencies', guard_path)
    need(spec is not None and spec.loader is not None, 'Exact metadata guard loader')
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    accepted = guard.require_dependencies(package, original)
    need(accepted['status'] == 'PASS_EXACT_ACCEPTED_CLAUSE_RULES_IMPORT_BINDING' and
         accepted['accepted_dependency_modules'] == 30 and accepted['complete_target_closure'] == 31 and
         accepted['protected_paths'] == 71 and
         accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] ==
         accepted['restoration_calls'] == 0 and accepted['native_enablement'] is False,
         'Accepted ClauseRules closure is checked as metadata only')
    pp, ip = D / 'harness/endpoint_plan.json', D / 'harness/import_inventory.json'
    inputs_path = D / 'harness/execution_inputs.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(inputs_path) == 'fce75d1d1cf2f938dcdbdd0382c29315b7b0dc18698e38e2012b78c3b92e4804',
         'Exact original endpoint inventory and input bytes')
    endpoint, inventory, inputs = (json.loads(p.read_bytes()) for p in (pp, ip, inputs_path))
    module = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.Seed196Constructor'
    need(plan['schema'] == 'p196-native-seed196-constructor-first-official-plan-v1' and
         plan['source_packet_commit'] == '8e33060e506c0905bf43fd8c50e358c4fcd7774d' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_native_seed196_constructor_41ada/hosted_first_compile' and
         plan['source_endpoint_plan_sha256'] == plan['published_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['import_inventory_sha256'] == INVENTORY_SHA and
         plan['module_count'] == 1 and plan['endpoint_count'] == 4 and len(plan['modules']) == 1,
         'One exact first same-object official target')
    row = plan['modules'][0]
    need(row['name'] == 'Seed196Constructor' and row['module'] == endpoint['module'] == module and
         endpoint['new_module_count'] == 1 and endpoint['endpoint_count'] == 4 and len(endpoint['endpoints']) == 4 and
         row['namespace'] == 'Agent104.DFASafety.NativeCNF.Seed196Constructor' and
         row['endpoints'] == ["constructor196_facts_sound","constructor196_rules_checked","constructor196_relabel","constructor196_same_assignment"] and
         [row['namespace'] + '.' + name for name in row['endpoints']] ==
         endpoint['endpoints'] and
         row['source_sha256'] == endpoint['source_sha256'] == '557f1c62e12dbb2dc7413dd61cdc141b9b6fcc34d63812436bb2447731b1a2e2' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['object_sha256'] == 'b60dd4eed29c794064a5e8d1e9a32a08c3db8dfff4cd80b81c4ee570a704b994' and row['object_bytes'] == 1417416 and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA,
         'Exact compiled source object and four endpoints')
    pins = accepted['accepted_module_pins']
    need(inventory['module'] == module and inventory['source_sha256'] == row['source_sha256'] and
         inventory['source_bytes'] == 14445 and inventory['accepted_dependency_modules'] == 30 and
         inventory['prospective_total_module_closure'] == 31 and len(inventory['modules']) == 30 and
         inventory['direct_p196_imports'] ==
         ['P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules'] and
         len(pins) == 30 and plan['accepted_module_pins'] == pins,
         'Exact accepted import graph from the original guarded compile')
    closure = dict(pins)
    closure[module] = {'source': row['source_sha256'], 'object': row['object_sha256']}
    need(plan['closures'] == {'Seed196Constructor': closure} and len(closure) == 31 and
         plan['accepted_import_module_count'] == 30 and
         plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0 and
         plan['source_recompile'] is False,
         'Complete same-object closure without any accepted dependency replay')
    compiled_path = ROOT / row['compile_receipt']
    need(sha(compiled_path) == 'f222bf8a450a572b77d5115c9c5ab1077a0eab23f882a32af873f045952182ca' == row['compile_receipt_sha256'],
         'Exact genuine original compile receipt')
    compiled = json.loads(compiled_path.read_bytes())
    protected = {entry['path']: entry['sha256'] for entry in inputs['protected_files']}
    need(len(protected) == len(inputs['protected_files']) == 71 and
         len(compiled['protected_inputs_before']) == 72 and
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
    need(len(existing) == 60, 'All accepted source and object files')
    return {'protected_existing_files': existing}
