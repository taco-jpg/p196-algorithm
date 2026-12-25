#!/usr/bin/env python3
"""Validate published original receipts only. No proof, decoder, or network calls."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
ORIGINAL = ROOT / 'original'
BASIS = Path('/workspace/scratch/d13-local-recovery/frontier/new17_monitor4_bound')
EXPECTED_PINS = Path('/workspace/scratch/d13-local-recovery/frontier/new17_monitor4_caller_status02/source_pins_chain.json')
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def raw(path):
    return path.read_bytes()

def load(path):
    return json.loads(path.read_text())

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

checks = []

def check(name, actual, expected=True):
    passed = actual == expected
    checks.append({'name': name, 'pass': passed})
    if not passed:
        raise AssertionError((name, actual, expected))

def audit(text, endpoints):
    found = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        if name in endpoints:
            check('unique axiom print ' + name, name not in found)
            found[name] = [s.strip() for s in body.split(',') if s.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        if name in endpoints:
            check('unique empty axiom print ' + name, name not in found)
            found[name] = []
    check('complete endpoint audit', set(found), set(endpoints))
    check('allowed endpoint axioms', all(set(v) <= ALLOWED_AXIOMS for v in found.values()))
    return found

def main():
    plan = load(ROOT / 'INTAKE_PLAN.json')
    records = load(ROOT / 'ORIGINAL_RECORDS.json')
    check('record inventory nonempty', bool(records))
    for name, record in records.items():
        data = raw(ORIGINAL / name)
        check('record SHA ' + name, digest(data), record['sha256'])
        check('record bytes ' + name, len(data), record['bytes'])
        check('record Git blob ' + name, git_blob(data), record['blob'])
    master = load(ORIGINAL / 'strict-object-verification.json')
    manifest = load(ORIGINAL / 'receipt_manifest.json')
    pins = load(EXPECTED_PINS)
    context = load(BASIS / 'accepted_context270.json')
    check('original source commit', master['source_commit'], plan['source_commit'])
    check('original branch', master['branch'], plan['branch'])
    check('manifest source commit', manifest['source_commit'], plan['source_commit'])
    check('manifest run', int(manifest['run_id']), plan['run_id'])
    check('manifest attempt', int(manifest['run_attempt']), 1)
    check('manifest lane', manifest['lane'], 'chain')
    check('manifest master status', manifest['status'], master['status'])
    check('terminal master status', master['status'] in ['passed', 'failed'])
    for name, sha in manifest['sha256'].items():
        check('receipt manifest hash ' + name, records[name]['sha256'], sha)
    check('accepted context modules exact', pins['modules'], context['modules'])
    check('accepted context count', len(context['modules']), 270)
    check('accepted context file count', len(context['files']), 720)
    check('frozen total input count', len(pins['files']), 724)
    for name, binding in context['files'].items():
        check('accepted input retained ' + name, pins['files'][name], binding)
    order = pins['target_order']
    check('four target order', order, plan['expected_target_order'])
    check('source caller hash', digest(raw(EXPECTED_PINS)), plan['expected_pins']['sha256'])
    check('source caller status', pins['status'], 'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT')
    completed = master.get('completed_targets', [])
    check('completed prefix', completed, order[:len(completed)])
    check('receipt completed prefix', manifest['completed_targets'], completed)
    check('dependency compilation forbidden', master['dependency_compilation'], False)
    check('dependency replay forbidden', master['dependency_replays_repeated'], False)
    check('old receipt rebinding forbidden', master['old_receipts_rebound'], False)
    check('graph query absent', master['graph_query_invocations'], 0)
    if 'manifest_sha256' in master:
        check('published caller exact', raw(ORIGINAL / 'source_pins.json'), raw(EXPECTED_PINS))
        check('master caller identity', master['manifest_sha256'], plan['expected_pins']['sha256'])
        check('master exact modules', master['modules'], pins['modules'])
        check('master exact target descriptors', master['target_source_bindings'], pins['targets'])
        check('master exact order', master['target_order'], order)
        check('master exact import count', master['target_reachable_project_dependency_count'], 187)
        preflight = load(ORIGINAL / 'preflight.json')
        check('preflight status', preflight['status'], 'passed')
        check('preflight accepted modules', preflight['verified_dependency_count'], 270)
        check('preflight inputs', preflight['input_files'], 724)
        check('preflight accepted import closure', preflight['initial_reachable'], 187)
        check('preflight original source', preflight['source_commit'], plan['source_commit'])
        check('preflight target order', preflight['target_order'], order)
        recovery = load(ORIGINAL / 'accepted270-recovery.json')
        check('original recovery unchanged in master', recovery, master['accepted270_recovery'])
        check('original recovery context binding', recovery['accepted_context_sha256'], plan['expected_context']['sha256'])
        check('original recovery dependency compilations', recovery['dependency_compilations'], 0)
        check('original recovery dependency replays', recovery['dependency_replays'], 0)
        check('original recovery old rows preserved', recovery['old_module_records_preserved'])
        check('original recovery no receipt rebinding', recovery['original_receipts_not_rebound'])
    if 'compiler_sha256' in master:
        check('compiler hash', master['compiler_sha256'], pins['expected_compiler_sha256'])
        check('checker hash', master['checker_sha256'], pins['expected_checker_sha256'])
        check('checker commit', master['checker_commit'], pins['checker_source_commit'])
        check('one Lean thread', master['LEAN_NUM_THREADS'], '1')
        check('one complete import root', master['single_complete_import_root'])
    if 'EXECUTION_GUARD.json' in records:
        guard = load(ORIGINAL / 'EXECUTION_GUARD.json')
        check('runtime guard single invocation', guard['invocations'], 1)
        check('runtime guard exact source', guard['source_commit'], plan['source_commit'])
        check('runtime guard exact run', int(guard['run_id']), plan['run_id'])
        check('runtime guard exact attempt', int(guard['run_attempt']), 1)
        check('runtime guard terminal', guard['status'], 'RETURNED_PASS' if master['status'] == 'passed' else 'RETURNED_FAILURE')
        check('runtime guard master hash', guard['receipt_sha256'], records['strict-object-verification.json']['sha256'])
    statuses = {}
    actions = master['actions']
    for index, module in enumerate(order):
        if module not in master['targets']:
            statuses[module] = 'unstarted'
            check('no unstarted target receipt ' + module, 'target-' + str(index) + '.json' not in records)
            continue
        target = master['targets'][module]
        statuses[module] = target['status']
        check('target original equality ' + module, load(ORIGINAL / ('target-' + str(index) + '.json')), target)
        binding = pins['targets'][module]
        check('target module ' + module, target['module'], module)
        check('target source ' + module, target['source_sha256'], binding['source_sha256'])
        check('target endpoint list ' + module, target['endpoints'], binding['endpoints'])
        check('target completed predecessors ' + module, target['completed_predecessors'], order[:index])
        check('target predecessor objects ' + module, target['predecessor_objects'], {m:master['targets'][m]['object_sha256'] for m in order[:index]})
        for field, stem in [('build','strict-build-'),('replay','official-same-object-replay-'),('endpoint_audit','audit-imported-endpoints-')]:
            if field not in target:
                continue
            action = target[field]
            name = stem + str(index)
            check('stage original record ' + name, load(ORIGINAL / (name + '.json')), action)
            check('stage belongs to original master ' + name, actions.count(action), 1)
            check('stage exact name ' + name, action['name'], name)
            check('stage log hash ' + name, records[name + '.log']['sha256'], action['log_sha256'])
            check('stage CPU cap ' + name, action['cpu_limit_seconds'], 1200)
            check('stage wall cap ' + name, action['wall_limit_seconds'], 1210)
            check('stage address cap ' + name, action['address_space_limit_bytes'], 8589934592)
            check('stage single CPU ' + name, len(action['cpu_affinity']), 1)
            check('stage thread count ' + name, action['LEAN_NUM_THREADS'], '1')
            check('stage exact Lean import root ' + name, action['LEAN_PATH'], master['LEAN_PATH'])
            expected = ([master['compiler'],'-j1','-DwarningAsError=true','-o',target['object'],target['source']] if field == 'build' else [master['checker'],module] if field == 'replay' else [master['compiler'],'-j1','-DwarningAsError=true',str(Path(action['log']).parent / ('AuditTarget' + str(index) + '.lean'))])
            check('stage exact command ' + name, action['command'], expected)
        if target['status'] != 'passed':
            check('failed target absent from completed ' + module, module not in completed)
            continue
        check('accepted target in completed ' + module, module in completed)
        check('accepted target terminal stage ' + module, target['stage'], 'complete')
        for field in ['build','replay','endpoint_audit']:
            check('accepted stage exit ' + module + ':' + field, target[field]['exit_code'], 0)
            check('accepted stage status ' + module + ':' + field, target[field]['status'], 'passed')
            check('accepted stage no timeout ' + module + ':' + field, target[field]['wall_timeout'], False)
        for field in ['object_unchanged_after_replay','source_unchanged','object_unchanged','strict_object_and_replayed_object_identical']:
            check('accepted identity flag ' + module + ':' + field, target[field])
        build_axioms = audit((ORIGINAL / ('strict-build-' + str(index) + '.log')).read_text(), binding['endpoints'])
        imported_axioms = audit((ORIGINAL / ('audit-imported-endpoints-' + str(index) + '.log')).read_text(), binding['endpoints'])
        check('build axioms exact ' + module, build_axioms, target['build_axioms'])
        check('imported axioms exact ' + module, imported_axioms, target['axioms'])
        check('same build/imported axioms ' + module, build_axioms, imported_axioms)
        expected_audit = 'import ' + module + '\n' + ''.join('#print axioms ' + name + '\n' for name in binding['endpoints'])
        check('audit source exact ' + module, (ORIGINAL / ('AuditTarget' + str(index) + '.lean')).read_text(), expected_audit)
        check('audit source hash ' + module, digest(expected_audit.encode()), target['audit_source_sha256'])
    if master['status'] == 'passed':
        check('all four completed', completed, order)
        check('all input bytes unchanged', master['all_input_bytes_unchanged'])
        check('all strict/replay object identities', master['strict_objects_and_replayed_objects_identical'])
        check('exact twelve original actions', [a['name'] for a in actions], [s+str(i) for i in range(4) for s in ['strict-build-','official-same-object-replay-','audit-imported-endpoints-']])
    publication = load(ORIGINAL / 'accepted-objects/manifest.json')
    check('publication source commit', publication['source_commit'], plan['source_commit'])
    check('publication master status', publication['original_gate_status'], master['status'])
    check('publication master digest', publication['original_master_sha256'], records['strict-object-verification.json']['sha256'])
    check('publication caller digest', publication['source_pins_sha256'], plan['expected_pins']['sha256'])
    check('publication selected target order', publication['selected'], order)
    check('publication accepted target set', set(publication['published']), set(completed))
    check('publication performs no proof', publication['compiler_or_replay_invoked'], False)
    check('publication preserves raw receipts', publication['raw_receipts_preserved'])
    check('publication helper identity', publication['publication_helper_sha256'], 'bbc69e609a9b98519cda5af1b029ab442c354934fc5405326d55a2ffef72c7f2')
    check('publication cap', publication['object_limit_bytes'], 33554432)
    for path, pin in publication['files'].items():
        rec = records['accepted-objects/' + path]
        check('publication file digest ' + path, rec['sha256'], pin['sha256'])
        check('publication file bytes ' + path, rec['bytes'], pin['bytes'])
    for module in completed:
        published = publication['published'][module]
        target = master['targets'][module]
        binding = pins['targets'][module]
        sidecar = load(ORIGINAL / 'accepted-objects/objects' / (module + '.json'))
        check('publication sidecar exact ' + module, sidecar, published)
        check('publication exact module ' + module, published['module'], module)
        check('publication original selector ' + module, published['selector'], ['targets',module])
        check('publication source hash ' + module, published['source_sha256'], binding['source_sha256'])
        check('publication source bytes ' + module, published['source_bytes'], binding['source_bytes'])
        source_record = records['accepted-objects/' + published['source_file']]
        check('publication source blob ' + module, source_record['blob'], binding['source_blob'])
        check('publication source record digest ' + module, source_record['sha256'], binding['source_sha256'])
        check('publication source record bytes ' + module, source_record['bytes'], binding['source_bytes'])
        check('publication object hash ' + module, published['object_sha256'], target['object_sha256'])
        check('publication roundtrip hash ' + module, published['roundtrip_sha256'], target['object_sha256'])
        check('publication roundtrip bytes ' + module, published['roundtrip_bytes'], published['object_bytes'])
        check('publication axioms exact ' + module, published['axioms'], target['axioms'])
        encoded_record = records['accepted-objects/' + published['encoded_object_file']]
        check('publication encoded digest ' + module, encoded_record['sha256'], published['base64_sha256'])
        check('publication encoded bytes ' + module, encoded_record['bytes'], published['base64_bytes'])
    pubstatus = load(ORIGINAL / 'publication-helper-status.json')
    check('publication helper exit', pubstatus['exit_code'], 0)
    check('publication helper no proof', pubstatus['proof_execution'], False)
    check('publication helper log hash', pubstatus['log_sha256'], records['publication-helper.log']['sha256'])
    proof_actions = [a for a in actions if a['name'].startswith(('strict-build-','official-same-object-replay-','audit-imported-endpoints-'))]
    check('only expected new proof action names', all(a['name'] in {s+str(i) for i in range(4) for s in ['strict-build-','official-same-object-replay-','audit-imported-endpoints-']} for a in proof_actions))
    result={'schema':'p196-monitor4-status02-original-receipt-validation.v1','status':'PASS','source_commit':plan['source_commit'],'run_id':plan['run_id'],'original_master_status':master['status'],'target_statuses':statuses,'completed_targets':completed,'completed_audits':sum(len(pins['targets'][m]['endpoints']) for m in completed),'checks':checks,'check_count':len(checks),'new_object_byte_checks':'REQUIRED_SEPARATELY_FOR_ACCEPTED_TARGETS','native_calls':0,'checker_calls':0,'decoder_calls':0,'query_calls':0}
    (ROOT/'RECEIPT_VALIDATION.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'checks':len(checks),'original_status':master['status'],'targets':statuses}))

if __name__ == '__main__':
    main()
