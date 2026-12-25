#!/usr/bin/env python3
"""Replay one newly compiled anchored-reachable module exactly once, then audit it."""
import argparse, hashlib, importlib.util, json, os, pathlib, re, sys
ROOT = pathlib.Path('/workspace/scratch/41adaf5a294f')
D = ROOT / 'profile_transition_image/first_compile'
A = ROOT / 'anchored_successor_normalization'
G = D / 'official_gate'
B = A / 'native/lean'
T = A / 'toolchain/lean-4.19.0-linux'
C = A / 'toolchain/p196-checker-4265/bin/lean4checker'
PLAN_SHA = '740d3959a02b5d134f6d8e500a70ca3c983d0ce155cb09b52407b78e4f3b7cf3'
SOURCE_PLAN_SHA = '89aaa0162e228a0a9b5f61af35b269afa80e12c25f6b8013c30f64913c2f91bd'
SOURCE_PACKET_COMMIT = 'fc3b2591de8f52683fbe79e992d3fe903ef5ab0e'
INVENTORY_SHA = '7789dc9c82aa7808d897dbc8a75fe8cd01a5205f3710b957cfef07f694714275'
ACCEPTED_REPORT_SHA = '41c701cce7dc878dba934359d9293081e731de22b985a9150b3446135eb2212a'
COMPILE_HARNESS_SHA = '0a792c48b8d2a99c5da380366b2804749d44b984ad5497544ee4ceef1a5c8614'
HELPER_SHA = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
def need(value, message):
    if not value: raise RuntimeError(message)
def sha(p):
    with p.open('rb') as f: return hashlib.file_digest(f, 'sha256').hexdigest()
def write(p, value):
    p.parent.mkdir(parents=True, exist_ok=True)
    temp = p.with_name(p.name + '.tmp')
    with temp.open('w') as f:
        json.dump(value, f, indent=2); f.write('\n'); f.flush(); os.fsync(f.fileno())
    os.replace(temp, p)
def _audit(raw, endpoints):
    observed = {}
    order = []
    text = raw.decode("utf-8")
    position = 0
    pattern = re.compile(
        r"\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
    while position < len(text):
        match = pattern.match(text, position)
        need(match is not None, "Unexpected fresh axiom-audit output")
        name, values = match.groups()
        need(name not in observed, "Duplicate axiom-audit endpoint")
        axioms = [] if values is None else [v.strip() for v in values.split(",") if v.strip()]
        need(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED_AXIOMS,
             "Unapproved or duplicate axiom")
        observed[name] = axioms
        order.append(name)
        position = match.end()
    need(order == endpoints, "Fresh axiom audit does not cover the exact ordered endpoints")
    return observed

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
    need(plan['source_packet_commit'] == SOURCE_PACKET_COMMIT and
         plan['source_packet_subdirectory'] == 'reproduction/actual196_profile_transition_image_41ada/first_compile_preparation' and
         plan['source_endpoint_plan_sha256'] == SOURCE_PLAN_SHA and
         plan['published_endpoint_plan_sha256'] == '89aaa0162e228a0a9b5f61af35b269afa80e12c25f6b8013c30f64913c2f91bd' and
         sha(D / 'prepared_source/harness/endpoint_plan.json') == plan['published_endpoint_plan_sha256'] and
         plan['module_count'] == 1 and plan['endpoint_count'] == 4 and
         len(plan['modules']) == 1, 'Sole new ProfileTransitionImage scope')
    row = plan['modules'][0]
    module = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage'
    need(row['name'] == 'ProfileTransitionImage' and row['module'] == module and
         source['module'] == module and source['module_count'] == 1 and
         source['endpoint_count'] == 4 and
         row['namespace'] == source['namespace'] == 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.TransitionImage' and
         row['endpoints'] == source['endpoints'] and
         row['source_sha256'] == source['source_sha256'] ==
         '8bbae83122a184bdf517f1d348f488455d47d33a292b3f838e15f4b7264a7ce5' and
         row['source'] == str(B.joinpath(*module.split('.')).with_suffix('.lean').relative_to(ROOT)) and
         row['object'] == str(B.joinpath(*module.split('.')).with_suffix('.olean').relative_to(ROOT)) and
         row['compile_harness_sha256'] == COMPILE_HARNESS_SHA, 'Exact new ProfileTransitionImage source')
    need(inventory['prospective_total_module_closure'] == 84 and inventory['accepted_dependency_modules'] == 83 and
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
    base_dependencies = dict(inherited)
    for key, module_name, primary_sha, expected_source, expected_object, audit_count, parent_count in (
        ('z', 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOutputSupport',
         'c5185247d4db3ba334813e467a10947579a0f808df497db7124ac64b87f17bd9',
         '9a258782c2da703bf5d4ee077015375af9e9f63dec34d34c52317ae2ec07c6d9',
         'fe3bddeb0188fadc0096c4681013696531f9a0e6ac7c59ba404a438db45c731b', 8, 79),
        ('route', 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcRouteProjection',
         'd191955b87078de8d2d337fb11535477dad7863a43e329ed26dfd5f6aaee61ba',
         'ccbc4df255d6150e4945d377ed7b5de0267ab6be5f437610a2c9dc72fb5c280b',
         '3fbed90b141cac5de39cde96c1b16c0335405eaef5c2ef63b4143e71ee234ff8', 4, 79),
        ('cutoff', 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ReachableCutoffLowerBound',
         'e83d49aa4d81b2098158679ea6f1fccd9c2f45935f285f3f0be546a409dadb55',
         'b8d088a4432b2a9546e399faad7b4dd3e0fbd21c68ed6f2989ca0f9c2ba5be54',
         '128c0f02bc9e0874234a42ed7bd76306c76d1a5d0a5245d9b6014ed7d6ef03e8', 8, 78)):
        report_path = ROOT / 'profile_strengthened_witness/first_compile/actual_dependency_evidence' / key / 'primary.json'
        need(sha(report_path) == primary_sha, 'Exact separately accepted dependency primary')
        report = json.loads(report_path.read_bytes())
        need(report['status'] == 'PASS' and type(report['incomplete_modules']) is int and
             report['incomplete_modules'] == 0 and
             type(report['module_count']) is int and report['module_count'] == 1 and
             type(report['fresh_kernel_replays']) is int and report['fresh_kernel_replays'] == 1 and
             type(report['fresh_endpoint_audits']) is int and report['fresh_endpoint_audits'] == audit_count and
             report['accepted_dependency_modules'] == parent_count and
             report['logical_module_count'] == parent_count + 1 and
             report['accepted_dependency_compiles'] == report['accepted_dependency_replays'] ==
             report['source_recompiles_during_official_gate'] == 0 and
             report['compiler_sha256'] == plan['compiler_sha256'] and
             report['checker_sha256'] == plan['checker_sha256'] and
             report['helper_sha256'] == HELPER_SHA, 'Complete separately accepted first proof')
        parent_pins = base_dependencies if key != 'cutoff' else rc['accepted_module_pins']
        need(len(parent_pins) == parent_count and report['accepted_module_pins'] == parent_pins,
             'Every original accepted parent pair is unchanged')
        need(len(report['modules']) == 1 and module_name not in inherited,
             'One distinct accepted dependency')
        record = report['modules'][0]
        need(record['module'] == module_name and record['source_sha256'] == expected_source and
             record['object_sha256'] == expected_object and
             ((key == 'cutoff' and record['first_successful_official_replay'] is True and
               type(record['prior_interrupted_official_attempts']) is int and
               record['prior_interrupted_official_attempts'] == 1) or
              (key != 'cutoff' and record['first_official_replay'] is True)) and
             len(record['endpoints']) == audit_count and
             record['closure_modules'] == parent_count + 1 and
             record['source_recompiles_during_official_gate'] == record['old_import_replays'] == 0,
             'Exact accepted dependency source, object and endpoint scope')
        if key == 'cutoff':
            need(report['original_interrupted_attempt_classification'] == 'UNKNOWN_NO_TERMINAL_RECEIPT_OBSERVED' and
                 report['original_interrupted_receipt_relabelled'] is False and
                 len(report['original_interruption_inputs']) == 16,
                 'Original interrupted Cutoff attempt remains unknown')
        inherited[module_name] = {'source': expected_source, 'object': expected_object}
    strengthened_path = D / 'actual_dependency_evidence/joint/primary.json'
    strengthened_review_path = D / 'actual_dependency_evidence/joint/independent_review.json'
    need(sha(strengthened_path) == '8f2a95a6104d2bed95dc2b9fb6875b61d2eb43a8eb7cf0b5659ffa65481d25d5' and
         sha(strengthened_review_path) == 'a54264f9840c9782c7a3d26496a91979da1ae60b5645c36a92c2dd726830e69f',
         'Exact accepted Joint primary and original independent acceptance')
    strengthened = json.loads(strengthened_path.read_bytes())
    strengthened_review = json.loads(strengthened_review_path.read_bytes())
    need(strengthened['status'] == 'PASS' and type(strengthened['incomplete_modules']) is int and
         strengthened['incomplete_modules'] == 0 and
         type(strengthened['module_count']) is int and strengthened['module_count'] == 1 and
         type(strengthened['fresh_kernel_replays']) is int and strengthened['fresh_kernel_replays'] == 1 and
         type(strengthened['fresh_endpoint_audits']) is int and strengthened['fresh_endpoint_audits'] == 1 and
         strengthened['accepted_dependency_modules'] == 82 and strengthened['logical_module_count'] == 83 and
         strengthened['accepted_dependency_compiles'] == strengthened['accepted_dependency_replays'] ==
         strengthened['source_recompiles_during_official_gate'] == 0 and
         strengthened['compiler_sha256'] == plan['compiler_sha256'] and
         strengthened['checker_sha256'] == plan['checker_sha256'] and
         strengthened['helper_sha256'] == HELPER_SHA,
         'Complete original accepted Joint one-module one-endpoint proof')
    need(len(inherited) == 82 and inherited == strengthened['accepted_module_pins'] and
         len(strengthened['modules']) == 1, 'Every original accepted Joint parent pair remains exact')
    strengthened_record = strengthened['modules'][0]
    need(strengthened_record['module'] == 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileStrengthenedWitness' and
         strengthened_record['source_sha256'] == '470cfcae189c67c674eab2c7a2b1ce98e93c1d9ec64a1b96d440346f4338baca' and
         strengthened_record['object_sha256'] == 'de56bd45618e070dd8b7eb8701bb2c460e870caab4b602e511eeb49f35c3a01e' and
         type(strengthened_record['object_bytes']) is int and strengthened_record['object_bytes'] == 203512 and
         strengthened_record['first_official_replay'] is True and strengthened_record['closure_modules'] == 83 and
         strengthened_record['endpoints'] == ['Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.concrete_strengthened_witness'] and
         strengthened_record['source_recompiles_during_official_gate'] == strengthened_record['old_import_replays'] == 0 and
         strengthened_record['module'] not in inherited, 'Actual accepted Joint source/object and first proof')
    need(strengthened_review['status'].startswith('PASS_') and
         strengthened_review['primary_sha256'] == sha(strengthened_path) and
         strengthened_review['source_sha256'] == strengthened_record['source_sha256'] and
         strengthened_review['object_sha256'] == strengthened_record['object_sha256'] and
         strengthened_review['official_receipt_sha256'] == strengthened_record['official_receipt_sha256'] and
         strengthened_review['invocation_receipt_sha256'] == strengthened_record['invocation_receipt_sha256'],
         'Exact original independent Joint acceptance chain')
    inherited[strengthened_record['module']] = {
        'source': strengthened_record['source_sha256'], 'object': strengthened_record['object_sha256']}
    need(len(inherited) == 83 and inherited == plan['accepted_module_pins'],
         'Exact accepted83 source/object identities')
    protected_files = []
    need({entry['module'] for entry in inventory['modules']} == set(inherited),
         'All and only accepted imports in inventory')
    for entry in inventory['modules']:
        identity = {'source': entry['source_sha256'], 'object': entry['object_sha256']}
        need(inherited[entry['module']] == identity, 'Inventory accepted identity')
        protected_files += [
            {'path': str(ROOT / entry['source']), 'sha256': entry['source_sha256'], 'bytes': entry['source_bytes']},
            {'path': str(ROOT / entry['object']), 'sha256': entry['object_sha256'], 'bytes': entry['object_bytes']}]
    need(len(protected_files) == 166, 'Complete accepted input files')
    return {'protected_existing_files': protected_files}
def protected(plan):
    out = {}
    for path, pin in plan['files'].items():
        p = ROOT / path
        need(p.is_file() and sha(p) == pin['sha256'] and p.stat().st_size == pin['bytes'], 'Evidence pin: ' + path)
        out[path] = pin['sha256']
    rest = json.loads((A / 'recovery/accepted_imports_restoration.json').read_bytes())
    need(rest['status'] == 'PASS_42_SOURCE_BOUND_CANONICAL_IMPORTS' and rest['module_count'] == 42, 'Import restoration scope')
    need(rest['compile_calls'] == rest['kernel_replays'] == rest['ledger_writes'] == 0, 'Restoration must not infer new acceptance')
    for row in rest['protected_files']:
        p = pathlib.Path(row['path'])
        need(p.is_file() and sha(p) == row['sha256'] and p.stat().st_size == row['bytes'], 'Changed accepted import: ' + str(p))
        out[str(p.relative_to(ROOT))] = row['sha256']
    inventory = source_scope(plan)
    for pin in inventory['protected_existing_files']:
        p = ROOT / pin['path']
        need(p.is_file() and sha(p) == pin['sha256'] and p.stat().st_size == pin['bytes'], 'Changed protected existing input')
        out[pin['path']] = pin['sha256']
    for row in plan['modules']:
        sp, op = ROOT / row['source'], ROOT / row['object']
        need(sha(sp) == row['source_sha256'], 'Changed owned source')
        need(op.is_file() and not op.is_symlink() and sha(op) == row['object_sha256'], 'Changed or undiscoverable owned object')
        need(op.stat().st_size == row['object_bytes'] >= 64 and op.open('rb').read(5) == b'olean', 'Invalid owned object')
        cp, log, snap = ROOT / row['compile_receipt'], ROOT / row['compile_log'], ROOT / row['source_snapshot']
        need(sha(cp) == row['compile_receipt_sha256'] and sha(log) == row['compile_log_sha256'], 'Changed original compile evidence')
        cr = json.loads(cp.read_bytes())
        need(cr['status'] == 'COMPILER_SUCCESS' and cr['returncode'] == 0, 'No successful compile')
        need(cr['module'] == row['module'] and cr['source_sha256'] == row['source_sha256'] == sha(snap), 'Compile source binding')
        need(cr['object_sha256'] == row['object_sha256'] and cr['object_bytes'] == row['object_bytes'], 'Compile object binding')
        need(cr['harness_sha256'] == row['compile_harness_sha256'] and cr['compiler_sha256'] == plan['compiler_sha256'], 'Compile tool binding')
        need(cr['compiler_log_sha256'] == sha(log) and cr['protected_inputs_unchanged'] is True and cr['protected_inputs_before'] == cr['protected_inputs_after'], 'Compile protection evidence')
        need(cr['official_replay'] is False and cr['old_import_build'] is False and cr['virtual_memory_limit_bytes'] == 8 * 1024**3 and cr['timeout_seconds'] <= 1200, 'Compile scope/limits')
        for p in [sp, op, cp, log, snap]: out[str(p.relative_to(ROOT))] = sha(p)
    need(sha(T / 'bin/lean') == plan['compiler_sha256'] and sha(C) == plan['checker_sha256'], 'Runtime identity')
    out[str((T/'bin/lean').relative_to(ROOT))] = plan['compiler_sha256']
    out[str(C.relative_to(ROOT))] = plan['checker_sha256']
    return out

def main():
    need(re.fullmatch(r'[0-9a-f]{64}', PLAN_SHA) is not None, 'Actual successful ProfileTransitionImage compile receipt must be frozen first')
    ap = argparse.ArgumentParser(); ap.add_argument('name', choices=['ProfileTransitionImage']); args = ap.parse_args()
    pp = G / 'plan.json'; hp = G / 'replay_owned_module.py'
    need(sha(pp) == PLAN_SHA and sha(hp) == HELPER_SHA, 'Frozen plan/helper')
    plan = json.loads(pp.read_bytes())
    need(plan['module_count'] == 1 and plan['endpoint_count'] == 4 and len(plan['modules']) == 1, 'Owned scope')
    row = next(r for r in plan['modules'] if r['name'] == args.name)
    review = json.loads((G / 'independent_replay_review.json').read_bytes())
    need(review['status'] == 'PASS_PROFILE_TRANSITION_IMAGE_FIRST_REPLAY_SOURCE_REVIEW' and review['plan_sha256'] == PLAN_SHA and review['wrapper_sha256'] == sha(pathlib.Path(__file__)) and review['helper_sha256'] == HELPER_SHA, 'Independent execution-boundary review')
    before = protected(plan)
    history = G / 'transport_kernel_verification' / args.name
    need(not list(history.glob('attempt_*')), 'Prior attempt exists; preserve its stages and review any recovery separately')
    repair = pathlib.Path('/tmp/p196_41ada_runtime_io_repair')
    need(not repair.exists() or (repair.is_dir() and not any(repair.iterdir())), 'Unpinned shared-library repair directory')
    os.environ['LEAN_SYSROOT'] = str(T)
    spec = importlib.util.spec_from_file_location('anchored_reachable_first_official_helper', hp)
    helper = importlib.util.module_from_spec(spec); spec.loader.exec_module(helper)
    helper.R, helper.D, helper.B, helper.T, helper.C = ROOT, G, B, T, C
    helper.NS = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.'
    helper.TARGETS = {args.name: ('AnchoredReachableOrder.InactiveTail.ProfileWitness.StrengthenedWitness.TransitionImage', row['endpoints'], row['source_sha256'], row['object_sha256'])}
    expected_closure = helper.closure(row['module'])
    allowed = {r['module']: {'source':r['source_sha256'],'object':r['object_sha256']} for r in plan['modules']}
    allowed.update(plan['accepted_module_pins'])
    restoration = json.loads((A / 'recovery/accepted_imports_restoration.json').read_bytes())
    for pins in restoration['modules']:
        objects = [p for p in pins['files'] if p['path'].endswith('.olean')]
        need(len(objects) == 1, 'One exact object per accepted import')
        allowed[pins['module']] = {'source':pins['source_sha256'],'object':objects[0]['sha256']}
    need(all(allowed.get(m) == pins for m,pins in expected_closure.items()), 'Exact transitive source/object closure')
    need(expected_closure == plan['closures'][args.name], 'Frozen complete target closure')
    invocation = G / 'invocations' / (args.name + '.json')
    need(not invocation.exists(), 'Prior wrapper invocation exists')
    base = {'schema':'p196-profile-transition-image-first-replay-invocation-v1','status':'RUNNING','module':row['module'],'plan_sha256':PLAN_SHA,'wrapper_sha256':sha(pathlib.Path(__file__)),'helper_sha256':HELPER_SHA,'LEAN_SYSROOT':str(T),'expected_closure':expected_closure,'protected_before':before,'source_recompile':False,'accepted_import_replays':0}
    write(invocation, base)
    sys.argv = [str(hp), args.name]
    try:
        helper.main()
        rp = history / 'attempt_0001/receipt.json'; rec = json.loads(rp.read_bytes())
        eps = [row['namespace'] + '.' + e for e in row['endpoints']]
        need(rec['status'] == 'PASS' and rec['module'] == row['module'] and rec['before'] == rec['after'] == expected_closure, 'Complete same-object replay')
        need(rec['endpoints'] == eps and rec['source_recompile'] is False and rec['address_space_limit_bytes'] == 8*1024**3 and rec['timeout_per_step'] == 1200, 'Official scope/limits')
        steps = rec['steps']; need([s['stage'] for s in steps] == ['official_kernel_replay','imported_axiom_audit'] and all(s['returncode'] == 0 for s in steps), 'Both fresh stages completed')
        for step in steps: need(sha(rp.parent / (step['stage'] + '.log')) == step['log_sha256'], 'Original stage log binding')
        need((rp.parent/'official_kernel_replay.log').read_text().strip() == 'replaying ' + row['module'], 'Exact replay target')
        audit_text = 'import ' + row['module'] + '\n' + '\n'.join('#print axioms ' + e for e in eps) + '\n'
        need((rp.parent/'AxiomAudit.lean').read_text() == audit_text, 'Fresh audit query bytes')
        axioms = _audit((rp.parent/'imported_axiom_audit.log').read_bytes(), eps)
        after = protected(plan); need(after == before, 'Protected input changed')
        base.update(status='PASS',official_receipt=str(rp.relative_to(ROOT)),official_receipt_sha256=sha(rp),ordered_axiom_audit=axioms,protected_after=after,official_replays=1,fresh_endpoint_audits=len(eps))
        write(invocation, base)
        print(json.dumps({'status':'PASS','module':row['module'],'receipt':str(invocation),'receipt_sha256':sha(invocation),'official_replays':1,'fresh_endpoint_audits':len(eps)}))
    except BaseException as exc:
        base.update(status='INCOMPLETE_OR_FAILED',error_type=type(exc).__name__,error=str(exc))
        try: base['protected_after'] = protected(plan)
        except BaseException as check_exc: base['protection_error'] = str(check_exc)
        write(invocation, base)
        raise
if __name__ == '__main__': main()
