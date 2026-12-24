import base64, gzip, hashlib, json, re, zipfile
from pathlib import Path

ROOT = Path('/workspace/scratch/37f1991d9790/terminal_bridge/accepted_51668216015')
ZIP = ROOT / 'P196_R77_Original18_Accepted_51668216015.zip'
OUT = Path('/tmp/p196_r77_terminal/accepted18_evidence')
OUT.mkdir(parents=True, exist_ok=True)
PREFIX = 'research/checkpoints/serotine77-terminal-bridge/accepted/51668216015'
RUN = 51668216015
CANDIDATE = 'dea6f509972d2de1fd856fa9faeb10d2cb86821c'
EXPECTED_ZIP = 'eee57f7a80012d2f351fd97f785ed686a5414016469aac23ba732b3f157bbe02'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
checks = []
def sha(b): return hashlib.sha256(b).hexdigest()
def git(b): return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
def check(condition, label):
    if not condition: raise AssertionError(label)
    checks.append(label)
def save(name, b):
    p = OUT / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(b)
    return {'path': name, 'bytes': len(b), 'sha256': sha(b), 'git_blob': git(b)}
def dump(name, data): return save(name, (json.dumps(data, indent=2, ensure_ascii=False) + '\n').encode())

check(ZIP.stat().st_size == 53743633 and sha(ZIP.read_bytes()) == EXPECTED_ZIP, 'original downloaded artifact exact SHA256 and size')
with zipfile.ZipFile(ZIP) as z:
    names = z.namelist()
    check(len(names) == len(set(names)), 'artifact member names unique')
    check(all(not n.startswith('/') and '..' not in Path(n).parts for n in names), 'artifact names confined')
    inventory = []
    for n in names:
        if not n.endswith('/'):
            b = z.read(n)
            inventory.append({'path': n, 'bytes': len(b), 'sha256': sha(b), 'git_blob': git(b)})
    dump('artifact-members.json', inventory)
    plan = json.loads(z.read('input_plan.json'))
    report = json.loads(z.read('global-verification.json'))
    check(report['status'] == 'passed' and report['source_commit'] == CANDIDATE, 'actual global result passed at exact candidate')
    check(report['verified_endpoint_count'] == 18 and len(report['verified_targets']) == 3, 'three modules and eighteen endpoints')
    check(report['reused_prior_native_stages'] == 2 and report['expected_new_proof_native_stages'] == 7, 'two original stages plus seven new stages')
    check(report['all_imports_unchanged'] and report['all_sources_unchanged'], 'all inputs preserved in runtime receipt')
    check(not report['accepted_dependency_compilation'] and not report['accepted_dependency_replay'], 'no accepted dependency native rerun')
    check(len(plan['accepted_modules']) == 391, 'exact accepted dependency cardinality391')
    for module, entry in plan['accepted_modules'].items():
        for kind in ('source', 'object'):
            b = z.read('payload/' + entry[kind])
            check(sha(b) == entry[kind + '_sha256'] and len(b) == entry[kind + '_bytes'], module + ' exact accepted ' + kind)
    check(len([n for n in names if n.startswith('payload/lib/') and n.endswith('.olean')]) == 394, '391 accepted and exactly three target objects')
    target_bindings = []
    all_endpoints = []
    stage_total = 0
    for idx, verified in enumerate(report['verified_targets']):
        module = verified['module']
        t = plan['targets'][module]
        base = str(Path(verified['receipt']).parent)
        receipt_bytes = z.read(verified['receipt'])
        r = json.loads(receipt_bytes)
        check(sha(receipt_bytes) == verified['receipt_sha256'], module + ' primary receipt hash')
        check(r['status'] == 'passed' and r['source_commit'] == CANDIDATE and r['module'] == module, module + ' actual successful exact receipt')
        check(set(r['endpoints']) == set(t['endpoints']), module + ' original endpoint names')
        src = z.read('payload/' + t['source'])
        obj = z.read('payload/' + t['object'])
        check(sha(src) == t['source_sha256'] == r['source_sha256'] and git(src) == t['source_git_blob'], module + ' original source byte identity')
        check(sha(obj) == r['object_sha256'] == verified['object_sha256'] and len(obj) == r['object_bytes'], module + ' exact same object')
        check(r['same_object_replayed'] and r['source_unchanged'] and r['accepted_imports_unchanged'], module + ' post-stage integrity')
        check(set(r['imported_axioms']) == set(t['endpoints']), module + ' complete imported axiom map')
        check(all(set(a) <= ALLOWED for a in r['imported_axioms'].values()), module + ' only allowed axioms')
        audit = z.read(base + '/AuditTarget.lean')
        check(sha(audit) == t['audit_sha256'], module + ' exact repaired full-type audit')
        audit_text = audit.decode()
        check(len(re.findall(r'^example\s*:', audit_text, re.M)) == len(t['endpoints']), module + ' explicit full-type audit count')
        check(len(re.findall(r'^#print axioms ', audit_text, re.M)) == len(t['endpoints']), module + ' original axiom query count')
        raw_audit = z.read(base + '/imported-types-and-axioms.log').decode()
        parsed = {m[1]: [s.strip() for s in m[2].split(',') if s.strip()] for m in re.finditer(r"'([^']+)' depends on axioms: \[([^]]*)\]", raw_audit)}
        parsed.update({m[1]: [] for m in re.finditer(r"'([^']+)' does not depend on any axioms", raw_audit)})
        check(parsed == r['imported_axioms'], module + ' raw audit log matches full declared axiom map')
        for stage in r['actions']:
            stage_total += 1
            actual = json.loads(z.read(base + '/' + stage['label'] + '.json'))
            check(actual == stage, module + ' original stage receipt ' + stage['label'])
            check(stage['exit_code'] == 0 and stage['passed'] and not stage['wall_timeout'], module + ' successful stage ' + stage['label'])
            check(sha(z.read(base + '/' + stage['log'])) == stage['log_sha256'], module + ' exact raw stage log ' + stage['label'])
            check(stage['address_space_bytes'] == 4294967296 and stage['cpu_seconds_limit'] == 1200 and stage['wall_seconds_limit'] == 1200 and stage['LEAN_NUM_THREADS'] == '1' and len(stage['cpu_affinity']) == 1, module + ' bounded native stage ' + stage['label'])
        if idx == 0:
            old = json.loads(z.read('resume_inputs/strict-object-verification.json'))
            check(old['status'] == 'failed', 'original failed first attempt remains failed')
            check(r['reused_actions'] == old['actions'][:2], 'original successful strict and replay receipts copied exactly')
            check(old['actions'][2]['exit_code'] == 1, 'original imported audit failure preserved')
            check(r['actions'][0]['label'] == 'imported-types-and-axioms' and len(r['actions']) == 1, 'first module only reran repaired imported audit')
            check(sha(z.read('resume_inputs/strict-object-verification.json')) == r['original_primary_receipt']['sha256'], 'original primary receipt exact hash')
            check(sha(obj) == old['object_sha256'], 'first object identical to originally compiled and replayed object')
            for stage in r['reused_actions']:
                check(json.loads(z.read('resume_inputs/' + stage['label'] + '.json')) == stage and stage['exit_code'] == 0 and sha(z.read('resume_inputs/' + stage['log'])) == stage['log_sha256'], 'original reused ' + stage['label'] + ' evidence exact')
        else:
            check([s['label'] for s in r['actions']] == ['strict-compile', 'official-same-object-replay', 'imported-types-and-axioms'], module + ' complete new three-stage gate')
        short = module.rsplit('.', 1)[1]
        source_info = save('sources/' + short + '.lean.txt', src)
        if idx == 0:
            transport = z.read('resume_inputs/StationaryFourthTerminalBridge.olean.gz.b64')
        else:
            transport = base64.b64encode(gzip.compress(obj, mtime=0)) + b'\n'
        check(gzip.decompress(base64.b64decode(transport)) == obj, module + ' round-trip object transport')
        object_info = save('objects/' + short + '.olean.gz.b64', transport)
        target_bindings.append({'module': module, 'status': 'ACCEPTED_STRICT_SAME_OBJECT_FULL_TYPE_AXIOMS', 'source': source_info, 'object': {'bytes': len(obj), 'sha256': sha(obj), 'transport': object_info}, 'receipt': {'path': 'raw/' + verified['receipt'], 'bytes': len(receipt_bytes), 'sha256': sha(receipt_bytes), 'git_blob': git(receipt_bytes)}, 'audit': {'path': 'raw/' + base + '/AuditTarget.lean', 'bytes': len(audit), 'sha256': sha(audit), 'git_blob': git(audit)}, 'endpoints': t['endpoints'], 'axioms': r['imported_axioms'], 'run': RUN, 'job': 159713831112, 'candidate': CANDIDATE, 'mathematical_source_checkpoint': report['mathematical_source_commit'], 'new_native_stages': len(r['actions']), 'reused_native_stages': len(r.get('reused_actions', [])), 'original_failure_checkpoint': 'edac9d29a475579b3c98ea07c43c7427fdc5e0d4'})
        all_endpoints.extend(t['endpoints'])
    check(stage_total == 7 and len(set(all_endpoints)) == 18, 'exact seven fresh proof stages and eighteen unique endpoints')
    for n in names:
        if not n.endswith('/') and not n.startswith(('payload/', 'original_inputs/')):
            save('raw/' + n, z.read(n))
    rawjob = (ROOT / 'raw_job.log').read_bytes()
    if len(rawjob.decode()) == 139634 and rawjob.endswith(b'\n\n'): rawjob = rawjob[:-1]
    check(len(rawjob.decode()) == 139633, 'complete raw provider job log preserved')
    save('raw_job.log', rawjob)
    dump('accepted-target-bindings.json', {'schema': 'p196-r77-original18-accepted-targets-v1', 'repository': 'taco-jpg/p196-algorithm', 'repository_prefix': PREFIX, 'run': RUN, 'job': 159713831112, 'candidate': CANDIDATE, 'artifact_id': 17800194581, 'artifact_sha256': EXPECTED_ZIP, 'artifact_bytes': ZIP.stat().st_size, 'targets': target_bindings})
    activation = json.loads((ROOT / 'original22_plan_before_acceptance.json').read_text())
    activation['status'] = 'ALL_ORIGINAL22_ACCEPTED_AWAITING_OWNER_CANONICAL_INTEGRATION'
    activation['accepted_endpoint_count'] = 22
    activation['pending_endpoint_count'] = 0
    activation['canonical_main_snapshot_status'] = 'HISTORICAL_ONLY_REQUIRES_FRESH_OWNER_RECONCILIATION'
    for entry in activation['modules'][1:]:
        binding = next(b for b in target_bindings if b['module'] == entry['module'])
        entry.update({'status': 'ACCEPTED_ISOLATED_MODULE', 'run': str(RUN), 'candidate': CANDIDATE, 'acceptance_repository_path': PREFIX, 'receipt_path': PREFIX + '/' + binding['receipt']['path'], 'receipt_sha256': binding['receipt']['sha256'], 'object_sha256': binding['object']['sha256'], 'object_transport_path': PREFIX + '/' + binding['object']['transport']['path']})
    activation['gate'] = {'original_isolated_four_modules_accepted': True, 'canonical_gate_ready': False, 'reason': 'Fresh owner source, main-ref, prerequisite and migration-path reconciliation remains required. Original isolated22 are accepted; this report does not claim a canonical main build.'}
    activation['p196_resolved'] = False
    dump('original22_canonical_activation_plan.json', activation)
    result = {'schema': 'p196-r77-actual-artifact-intake-v1', 'status': 'PASS', 'run': RUN, 'job': 159713831112, 'candidate': CANDIDATE, 'artifact': {'id': 17800194581, 'sha256': EXPECTED_ZIP, 'bytes': ZIP.stat().st_size, 'member_count': len(inventory)}, 'accepted_dependency_pairs_checked': 391, 'accepted_target_modules': 3, 'accepted_endpoints': 18, 'new_proof_native_stages': 7, 'original_successful_native_stages_reused': 2, 'root_intake_native_calls': 0, 'old_failed_audit_retained': True, 'original_sources_unchanged': True, 'allowed_axioms': sorted(ALLOWED), 'checks_passed': len(checks), 'checks': checks, 'p196_resolved': False}
    dump('artifact-intake.json', result)
    print(json.dumps({k:v for k,v in result.items() if k != 'checks'}, indent=2))
