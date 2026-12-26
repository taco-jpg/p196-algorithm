def accepted_primary_view(group, original, acceptance, contract):
    """Normalize only the two pinned original report schemas without rewriting them."""
    need(original['schema'] == contract['primary_schema'] and
         original['status'] == contract['primary_status'] and
         type(original['modules']) is list and len(original['modules']) == 1,
         'Exact accepted primary schema and original target')
    primary = dict(original)
    row = dict(original['modules'][0])
    if group == 'characterization':
        need(original['status'] == 'PASS' and
             acceptance['status'] == 'PASS_PROFILE_SEPARATOR_CHARACTERIZATION_ORIGINAL_FULL_ACCEPTANCE',
             'Genuine Characterization full acceptance')
        primary['plan_sha256'] = row['plan_sha256']
        primary['wrapper_sha256'] = row['wrapper_sha256']
    else:
        need(group == 'compact' and original['status'] == row['status'] == 'FULL_KERNEL_PASS' and
             original['full_kernel_acceptance'] is True and original['source_recompile'] is False and
             original['incomplete_official_modules'] == [] and
             acceptance['status'] == 'PASS_PROFILE_COMPACT_TRANSITION_SEPARATOR_ORIGINAL_FULL_ACCEPTANCE',
             'Genuine Compact full acceptance after its preserved wrapper-only failure')
        need(type(original['complete_recovery_protected_key_count']) is int and
             original['complete_recovery_protected_key_count'] ==
             len(original['complete_recovery_protected_inputs']) == acceptance['recovery_protected_paths'] and
             original['original_official_protected_key_count'] ==
             len(original['protected_inputs']) == acceptance['original_official_protection_entries'],
             'Complete original Compact recovery and official protection maps')
        primary.update(status='PASS',
                       accepted_dependency_modules=original['accepted_import_module_count'],
                       accepted_dependency_compiles=original['old_import_compiles'],
                       accepted_dependency_replays=original['old_proof_replays'],
                       source_recompiles_during_official_gate=0, incomplete_modules=0,
                       protected_file_count=original['original_official_protected_key_count'],
                       plan_sha256=acceptance['original_plan_sha256'],
                       wrapper_sha256=acceptance['recovery_wrapper_sha256'],
                       additional_protected_inputs=original['complete_recovery_protected_inputs'])
        row['endpoints'] = [row['namespace'] + '.' + name for name in row['endpoints']]
        row['invocation_receipt_sha256'] = row['official_invocation_sha256']
    primary['modules'] = [row]
    return primary

def source_scope(plan):
    pp = D / 'harness/endpoint_plan.json'
    ip = D / 'harness/import_inventory.json'
    old = ROOT / 'anchored_reachable_normalization/verification.json'
    anchored = A / 'verification.json'
    bridge = ROOT / 'anchored_reachable_constructor/verification.json'
    tail = ROOT / 'inactive_tail_canonicalization/verification.json'
    restoration = ROOT / 'inactive_tail_canonicalization/native_witness/import_recovery/accepted_imports_restoration.json'
    native_report = ROOT / 'inactive_tail_canonicalization/native_witness/verification.json'
    additional_restoration = ROOT / 'inactive_tail_concrete_witness/import_recovery/accepted_imports_restoration.json'
    profile_report = ROOT / 'inactive_tail_concrete_witness/verification.json'
    need(sha(pp) == SOURCE_PLAN_SHA and sha(ip) == INVENTORY_SHA and
         sha(old) == ACCEPTED_REPORT_SHA and
         sha(anchored) == 'd5ac73fbe1182f17fa362da897ed5a324b34bd693b5fc30032c0ce280b49b3aa' and
         sha(bridge) == 'a7b9167590a9506ccf8d00cdaaacf8cdfe3f772383b870c7a1ab381007866713' and
         sha(tail) == 'f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0' and
         sha(restoration) == '4237c852bb3d982af77f886a47f90e2a032c071eb4141998a90fde467593f79b' and
         sha(native_report) == '177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38' and
         sha(additional_restoration) == '4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677' and
         sha(profile_report) == 'b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee',
         'Exact new plan and separate accepted3/7,4/16,1/3,1/14 reports')
    source, inventory = json.loads(pp.read_bytes()), json.loads(ip.read_bytes())
    accepted, prior = json.loads(old.read_bytes()), json.loads(anchored.read_bytes())
    joint = json.loads(bridge.read_bytes())
    inactive, recovery = json.loads(tail.read_bytes()), json.loads(restoration.read_bytes())
    native, extra = json.loads(native_report.read_bytes()), json.loads(additional_restoration.read_bytes())
    profile = json.loads(profile_report.read_bytes())
    need(profile['status'] == 'PASS' and profile['module_count'] == profile['fresh_kernel_replays'] == 1
         and profile['fresh_endpoint_audits'] == 9 and profile['incomplete_modules'] == 0,
         'Prior ProfileWitness1/9 acceptance')
    need(accepted['status'] == 'PASS' and accepted['module_count'] ==
         accepted['fresh_kernel_replays'] == 3 and accepted['fresh_endpoint_audits'] == 7 and
         accepted['incomplete_modules'] == 0, 'Prior reachable3/7 acceptance')
    need(prior['status'] == 'PASS' and prior['module_count'] ==
         prior['fresh_kernel_replays'] == 4 and prior['fresh_endpoint_audits'] == 16 and
         prior['incomplete_modules'] == 0, 'Prior anchored4/16 acceptance')
    need(joint['status'] == 'PASS' and joint['module_count'] ==
         joint['fresh_kernel_replays'] == 1 and joint['fresh_endpoint_audits'] == 3 and
         joint['incomplete_modules'] == 0, 'Prior joint Bridge1/3 acceptance')
    need(inactive['status'] == 'PASS' and inactive['module_count'] ==
         inactive['fresh_kernel_replays'] == 1 and inactive['fresh_endpoint_audits'] == 14 and
         inactive['incomplete_modules'] == 0, 'Prior InactiveTail1/14 acceptance')
    need(native['status'] == 'PASS' and native['module_count'] == native['fresh_kernel_replays'] == 1
         and native['fresh_endpoint_audits'] == 5 and native['incomplete_modules'] == 0,
         'Prior NativeWitness1/5 acceptance')
    need(plan['source_packet_commit'] == '2f9a4c5c3ea80d3c39a87af6c0a4a828012b5f79' and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_profile_compact_numeric_clause_41ada/hosted_repair1_compile' and
         plan['source_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['published_endpoint_plan_sha256'] == '4ea0a69fed6abcb1ff861e5c6701b01159cbccdd595306762c4df1113160d105' and
         sha(pp) == plan['published_endpoint_plan_sha256'] and
         plan['module_count'] == 1 and plan['endpoint_count'] == 6 and
         len(plan['modules']) == 1, 'Sole new ProfileCompactNumericClause scope')
    row = plan['modules'][0]
    module = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'
    need(row['name'] == 'ProfileCompactNumericClause' and row['module'] == module and
         source['module'] == module and source['module_count'] == 1 and
         source['endpoint_count'] == 6 and
         row['namespace'] == source['namespace'] == 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness.FiniteClause.Separator.Compact.Numeric' and
         row['endpoints'] == ['negative_id_is_signed_negation', 'numeric_clause_length', 'numeric_clause_iff',
                              'checked_certificate_unreachable', 'checked_numeric_clause_valid',
                              'numeric_clause_rejects_reference'] and
         source['endpoints'] == source['qualified_endpoints'] ==
         [row['namespace'] + '.' + name for name in row['endpoints']] and
         source['direct_imports'] == ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'] and
         row['source_sha256'] == source['source_sha256'] ==
         '396c21e61a45a61dd83653d2dac86168980e19267f67b09e250a467e86b42848' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA, 'Exact new ProfileCompactNumericClause source')
    need(inventory['prospective_total_module_closure'] == 86 and inventory['accepted_dependency_modules'] == 85 and
         inventory['old_import_compiles'] == inventory['old_import_replays'] == 0,
         'Source inventory scope')
    inherited = dict(accepted['accepted_module_pins'])
    for record in accepted['modules'] + prior['modules']:
        identity = {'source': record['source_sha256'], 'object': record['object_sha256']}
        need(record['module'] not in inherited or inherited[record['module']] == identity,
             'Conflicting accepted source/object')
        inherited[record['module']] = identity
    need(len(inherited) == 49 and inherited == joint['accepted_module_pins'],
         'Exact inherited49 matching accepted Bridge report')
    for record in joint['modules']:
        need(record['module'] not in inherited, 'Bridge is a separate accepted target')
        inherited[record['module']] = {'source': record['source_sha256'], 'object': record['object_sha256']}
    need(len(inherited) == 50 and inherited == inactive['accepted_module_pins'],
         'Exact prior50 matching accepted InactiveTail report')
    for record in inactive['modules']:
        need(record['module'] not in inherited, 'InactiveTail is a separate accepted target')
        inherited[record['module']] = {'source': record['source_sha256'], 'object': record['object_sha256']}
    need(len(inherited) == 51, 'Existing accepted51 before exact import restoration')
    need(recovery['status'] == 'PASS_EXACT_SOURCE_OBJECT_RESTORATION' and
         recovery['module_count'] == len(set(recovery['modules'])) == 15 and
         recovery['source_compilations'] == recovery['official_replays'] ==
         recovery['accepted_proof_replays'] == recovery['ledger_writes'] == 0 and
         recovery['prior_protected_inputs_before'] == recovery['prior_protected_inputs_after'] and
         recovery['prior_protected_inputs_unchanged'] is True and
         recovery['historical_traces_or_acceptance_keys_reassigned'] is False,
         'Genuine prior imported objects without new acceptance or replay')
    restored = {}
    need(len(recovery['protected_files']) == 30, 'Exactly fifteen original source/object pairs')
    for entry in recovery['protected_files']:
        need(entry['module'] in recovery['modules'] and entry['kind'] in {'source','object'},
             'Restored input scope')
        identity = restored.setdefault(entry['module'], {})
        need(entry['kind'] not in identity, 'Duplicate restored input')
        identity[entry['kind']] = entry['sha256']
    need(set(restored) == set(recovery['modules']), 'Complete restored set')
    for module_name, identity in restored.items():
        need(set(identity) == {'source','object'} and module_name not in inherited,
             'Exact disjoint restored pair')
        inherited[module_name] = identity
    need(len(inherited) == 66 and inherited == native['accepted_module_pins'],
         'Exact accepted66 before the NativeWitness target')
    for record in native['modules']:
        need(record['module'] not in inherited, 'NativeWitness is a separate accepted target')
        inherited[record['module']] = {'source': record['source_sha256'], 'object': record['object_sha256']}
    need(len(inherited) == 67, 'Exact accepted67 before nine restored imports')
    need(extra['status'] == 'PASS_EXACT_SOURCE_OBJECT_RESTORATION' and
         extra['module_count'] == len(set(extra['modules'])) == 9 and
         extra['complete_dependency_count'] == 76 and extra['complete_closure_count'] == 77 and
         extra['source_compilations'] == extra['official_replays'] == extra['finite_table_rechecks'] ==
         extra['solver_queries'] == extra['ledger_writes'] == 0 and
         extra['prior_protected_inputs_before'] == extra['prior_protected_inputs_after'] and
         extra['prior_protected_inputs_unchanged'] is True and
         len(extra['prior_protected_inputs_before']) == 182 and
         extra['historical_keys_or_traces_reassigned'] is False,
         'Exact nine accepted imports with original182 expectations preserved')
    newly_restored = {}
    need(len(extra['protected_files']) == 18, 'Exactly nine additional pairs')
    for entry in extra['protected_files']:
        need(entry['module'] in extra['modules'] and entry['kind'] in {'source','object'},
             'Additional restored input scope')
        identity = newly_restored.setdefault(entry['module'], {})
        need(entry['kind'] not in identity, 'Duplicate additional input')
        identity[entry['kind']] = entry['sha256']
    need(set(newly_restored) == set(extra['modules']), 'Complete additional set')
    for module_name, identity in newly_restored.items():
        need(set(identity) == {'source','object'} and module_name not in inherited,
             'Exact disjoint additional pair')
        inherited[module_name] = identity
    need(len(inherited) == 76 and inherited == extra['accepted_dependency_identities'] ==
         profile['accepted_module_pins'], 'Exact accepted76 before ProfileWitness')
    for record in profile['modules']:
        need(record['module'] not in inherited, 'ProfileWitness is a separate accepted target')
        inherited[record['module']] = {'source': record['source_sha256'], 'object': record['object_sha256']}
    reverse_report = ROOT / 'collector_reverse_correspondence/verification.json'
    need(sha(reverse_report) == '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b',
         'Exact accepted Reverse1/4 primary report')
    reverse = json.loads(reverse_report.read_bytes())
    need(reverse['status'] == 'PASS' and reverse['module_count'] == reverse['fresh_kernel_replays'] == 1
         and reverse['fresh_endpoint_audits'] == 4 and reverse['incomplete_modules'] == 0
         and reverse['compiler_sha256'] == plan['compiler_sha256']
         and reverse['checker_sha256'] == plan['checker_sha256'], 'Actual separate Reverse1/4 acceptance')
    need(len(inherited) == 77 and inherited == reverse['accepted_module_pins'],
         'Exact accepted77 preserved by Reverse1/4')
    for record in reverse['modules']:
        need(record['module'] not in inherited, 'Reverse target is a separate accepted dependency')
        inherited[record['module']] = {'source':record['source_sha256'],'object':record['object_sha256']}
    rc_report = ROOT / 'profile_rc_least_witness/verification.json'
    need(sha(rc_report) == '916736737e1093a83f87ee42dbfc087edd94b6ebfad7f8a9cb4d7c642a802b1e',
         'Exact accepted RcLeastWitness1/8 primary report')
    rc = json.loads(rc_report.read_bytes())
    need(rc['status'] == 'PASS' and rc['module_count'] == rc['fresh_kernel_replays'] == 1
         and rc['fresh_endpoint_audits'] == 8 and rc['incomplete_modules'] == 0
         and rc['compiler_sha256'] == plan['compiler_sha256']
         and rc['checker_sha256'] == plan['checker_sha256'], 'Actual separate RcLeastWitness1/8 acceptance')
    need(len(inherited) == 78 and inherited == rc['accepted_module_pins'],
         'Exact accepted78 preserved by RcLeastWitness1/8')
    for record in rc['modules']:
        need(record['module'] not in inherited, 'RcLeastWitness is a separate accepted dependency')
        inherited[record['module']] = {'source':record['source_sha256'],'object':record['object_sha256']}
    need(len(inherited) == 79, 'Exact accepted79 ancestor identities remain unchanged')
    ancestor_pairs = dict(inherited)
    contracts_path = G / 'accepted_dependency_contracts.json'
    need(sha(contracts_path) == '7250eeec277a1c8932bdbf025ca6cdf6f37598a03c2d990a77b3ddd64087742c',
         'Exact original Compact acceptance contract')
    contracts = json.loads(contracts_path.read_bytes())
    need(contracts['status'] == 'BOUND_ACTUAL_COMPACT_ACCEPTANCE' and
         contracts['module'] == module and contracts['source_sha256'] == row['source_sha256'] and
         contracts['dependency_count'] == 85 and contracts['target_closure'] == 86 and
         set(contracts['groups']) == {'compact'},
         'Only the genuinely accepted Compact direct parent')
    common = None
    accepted_targets = {}
    for group in ('compact',):
        contract = contracts['groups'][group]
        primary_path = D / 'actual_dependency_evidence' / group / 'primary.json'
        review_path = D / 'actual_dependency_evidence' / group / 'independent_review.json'
        need(sha(primary_path) == contract['primary_sha256'] and
             sha(review_path) == contract['independent_review_sha256'],
             'Exact original parent primary and independent full acceptance')
        original = json.loads(primary_path.read_bytes())
        acceptance = json.loads(review_path.read_bytes())
        report = accepted_primary_view(group, original, acceptance, contract)
        need(report['status'] == 'PASS' and
             report['module_count'] == report['fresh_kernel_replays'] == 1 and
             report['fresh_endpoint_audits'] == len(contract['endpoints']) and
             report['incomplete_modules'] == report['accepted_dependency_compiles'] ==
             report['accepted_dependency_replays'] == report['source_recompiles_during_official_gate'] == 0 and
             report['compiler_sha256'] == plan['compiler_sha256'] and
             report['checker_sha256'] == plan['checker_sha256'] and
             report['plan_sha256'] == contract['plan_sha256'] and
             report['wrapper_sha256'] == contract['wrapper_sha256'] and
             len(report['accepted_module_pins']) == contract['accepted_dependencies'] == 84 and
             len(report['modules']) == 1,
             'Original Compact 1/2 retains every accepted import')
        common_pairs = report['accepted_module_pins']
        need(all(common_pairs.get(name) == pins for name, pins in ancestor_pairs.items()),
             'All seventy-nine historical ancestor identities are preserved')
        if common is None:
            common = dict(common_pairs)
        record = report['modules'][0]
        dependency_module = contract['module']
        need(record['module'] == dependency_module and dependency_module not in common_pairs and
             dependency_module not in accepted_targets and record['endpoints'] == contract['endpoints'] and
             record['source_sha256'] == contract['source_sha256'] and
             record['source_bytes'] == contract['source_bytes'] and
             record['object_sha256'] == contract['object_sha256'] and
             record['object_bytes'] == contract['object_bytes'] and
             record['compile_receipt_sha256'] == contract['compile_receipt_sha256'],
             'Each accepted direct parent contributes exactly its original source/object pair')
        accepted_targets[dependency_module] = {
            'source': record['source_sha256'], 'object': record['object_sha256']}
    need(common is not None and len(common) == 84 and len(accepted_targets) == 1 and
         not set(common).intersection(accepted_targets), 'Exact disjoint parent union')
    inherited = dict(common)
    inherited.update(accepted_targets)
    need(len(inherited) == 85 and inherited == plan['accepted_module_pins'],
         'Exact accepted85 source/object union')
    protected_files = []
    need({entry['module'] for entry in inventory['modules']} == set(inherited),
         'All and only accepted imports in inventory')
    for entry in inventory['modules']:
        identity = {'source': entry['source_sha256'], 'object': entry['object_sha256']}
        need(inherited[entry['module']] == identity, 'Inventory accepted identity')
        protected_files += [
            {'path': str(ROOT / entry['source']), 'sha256': entry['source_sha256'], 'bytes': entry['source_bytes']},
            {'path': str(ROOT / entry['object']), 'sha256': entry['object_sha256'], 'bytes': entry['object_bytes']}]
    need(len(protected_files) == 170, 'Complete accepted input files')
    return {'protected_existing_files': protected_files}