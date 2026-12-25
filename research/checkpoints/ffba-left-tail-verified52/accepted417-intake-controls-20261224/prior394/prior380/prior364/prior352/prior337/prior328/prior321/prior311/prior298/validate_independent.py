#!/usr/bin/env python3
"""Independent artifact/data validation only; never import or execute intake code."""
import ast
import hashlib
import json
import re
import stat
import sys
import time
import zipfile
from pathlib import Path, PurePosixPath

FROZEN = Path('/workspace/scratch/ffba608bf883/provenance/accepted298_intake_preparation/frozen')
ARTIFACT = Path('/workspace/scratch/ffba608bf883/provenance/completion18_terminal_51674348198/transport/P196_Completion18_Original_51674348198.zip')
EXPECTED = Path('/workspace/scratch/ffba608bf883/provenance/accepted298_root_expected.json')
OUTPUT = Path(__file__).resolve().parent
LEAN_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
ALLOW_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
FIELDS = ['imports', 'module', 'object_sha256', 'source_sha256']
ATTEMPTS = []

def audit(event, args):
    forbidden = ('subprocess.', 'socket.connect', 'socket.getaddrinfo', 'os.exec', 'os.spawn', 'os.posix_spawn', 'os.fork', 'os.system')
    if any(event.startswith(x) for x in forbidden):
        ATTEMPTS.append(event)
        raise RuntimeError('External process/network action is forbidden: ' + event)

sys.addaudithook(audit)

def check(ok, label):
    if not ok:
        raise ValueError(label)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def file_digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for part in iter(lambda: f.read(4 * 1024 * 1024), b''):
            h.update(part)
    return h.hexdigest()

def canonical(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(',', ':')).encode()

def project(row):
    return {k: row[k] for k in FIELDS}

def safe(name):
    p = PurePosixPath(name)
    check(not p.is_absolute() and '..' not in p.parts and '\\' not in name, 'Unsafe relative name: ' + name)

def pin_bytes(raw, pin, label):
    check(digest(raw) == pin['sha256'], 'SHA256 mismatch: ' + label)
    if 'bytes' in pin:
        check(len(raw) == pin['bytes'], 'Length mismatch: ' + label)
    return raw

def without_comments(text):
    # Only lexical comment removal is needed for the existing import declarations.
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1; out.append('  '); i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1; out.append('  '); i += 2
        elif depth:
            out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0:
                break
            out.append('\n'); i = j + 1
        else:
            out.append(text[i]); i += 1
    check(depth == 0, 'Unclosed source comment')
    return ''.join(out)

def imports(raw):
    result = []
    for line in without_comments(raw.decode('utf-8')).splitlines():
        m = re.match(r'^\s*import\s+(.+?)\s*$', line)
        if m:
            names = m.group(1).split()
            check(all(re.fullmatch(r'[A-Za-z0-9_.]+', n) for n in names), 'Unexpected import syntax')
            result.extend(names)
    return result

def axioms(raw):
    text = raw.decode('utf-8')
    result = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S):
        check(name not in result, 'Duplicate endpoint axiom record: ' + name)
        result[name] = [v.strip() for v in body.split(',') if v.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        check(name not in result, 'Duplicate empty axiom record')
        result[name] = []
    return result

def source_functions(text):
    tree = ast.parse(text)
    return {n.name: n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}

def call_name(node):
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        base = call_name(node.value)
        return (base + '.' if base else '') + node.attr
    return ''

def main():
    started = time.time()
    check(OUTPUT != FROZEN and FROZEN not in OUTPUT.parents, 'Output overlaps frozen inputs')
    original_files = sorted(p for p in FROZEN.rglob('*') if p.is_file())
    check(not any(p.is_symlink() for p in FROZEN.rglob('*')), 'Frozen symlink found')
    before = {p.relative_to(FROZEN).as_posix(): {'bytes': p.stat().st_size, 'sha256': file_digest(p)} for p in original_files}
    check(len(before) == 89, 'Frozen89 inventory differs')
    control = json.loads((FROZEN / 'control_manifest.json').read_bytes())
    check(set(before) == set(control['files']) | {'control_manifest.json'}, 'Outer frozen inventory differs')
    check(all(before[n] == v for n, v in control['files'].items()), 'Outer frozen pin differs')
    config = json.loads((FROZEN / 'cohort_binding.json').read_bytes())
    core = json.loads((FROZEN / 'accepted298_core.json').read_bytes())
    bindings = json.loads((FROZEN / 'completion18_original_bindings.json').read_bytes())
    expected = json.loads(EXPECTED.read_bytes())
    check(before['intake_reuse298.py']['sha256'] == 'db1eb9da764aeca786f4be73ae50327b7ea5341cb60bb89bdcc3cf89b33f1f03', 'Adapter pin differs')
    check(before['cohort_binding.json']['sha256'] == 'b28f6c4e89bd32255194fdf0d640f24198f5d2723a5b30ae77b3749db808c1b7', 'Config pin differs')
    check(before['accepted298_core.json']['sha256'] == config['core298_sha256'] == 'ff6b2ba9fd6853d74550e3ce24d2c35e6552df701eb9613367d94ccce2887bd3', 'Core pin differs')
    check(before['completion18_original_bindings.json']['sha256'] == config['preserved_original_bindings_sha256'], 'Original binding pin differs')
    check(len(config['prior289_files']) == 80, 'Prior80 count differs')
    prior_map = {n: before['prior289/' + n] for n in config['prior289_files']}
    check(prior_map == config['prior289_files'], 'Prior80 exact bytes differ')
    prior_canonical = digest(canonical(prior_map))
    check(prior_canonical == expected['prior80_canonical_sha256'], 'Root-independent prior80 digest differs')
    check(ARTIFACT.stat().st_size == config['artifact']['bytes'] == 144396058, 'Original artifact size differs')
    artifact_sha = file_digest(ARTIFACT)
    check(artifact_sha == config['artifact']['sha256'] == 'f5266eae256406593fdaf107b5b76bb9788ac30ecb001cc2166d43eddf63b84c', 'Original artifact digest differs')
    cohort = config['cohort']
    check(len(config['prior_history_members']) == 723 and len(cohort['files']) == 182, 'History/current evidence count differs')
    accepted_rows, success_records, failure_records, blocked_records = [], [], [], []
    endpoint_count = 0
    with zipfile.ZipFile(ARTIFACT) as archive:
        names = archive.namelist()
        check(len(names) == len(set(names)) == 1749, 'Original ZIP member inventory differs')
        for info in archive.infolist():
            safe(info.filename)
            check(not stat.S_ISLNK(info.external_attr >> 16), 'Original ZIP symlink found')
        check(archive.testzip() is None, 'Original ZIP CRC failure')
        def read(name):
            safe(name)
            return archive.read(name)
        def json_member(name):
            return json.loads(read(name))
        def current(name):
            return json_member(cohort['files'][name]['member'])
        for name, pin in config['prior_history_members'].items():
            pin_bytes(read(name), pin, name)
        for name, pin in cohort['files'].items():
            safe(name)
            pin_bytes(read(pin['member']), pin, name)
        check(len(expected['receipts']) == 17, 'Root receipt count differs')
        for name, value in expected['receipts'].items():
            wanted = value['sha256'] if isinstance(value, dict) else value
            check(digest(read(name)) == wanted, 'Root-independent original receipt differs: ' + name)
        gate, plan, manifest, registry = current('gate_receipt.json'), current('plan.json'), current('target_manifest.json'), current('registry.json')
        original289 = current('accepted289.json')
        prior_core = json.loads((FROZEN / 'prior289/accepted289_core.json').read_bytes())
        check(isinstance(original289, list) and len(original289) == 289, 'Original289 rows differ')
        check([project(r) for r in original289] == prior_core['pairs'], 'Original289 differs from frozen prior core')
        check(plan['accepted'] == original289 and plan['new_targets'] == manifest['targets'], 'Original plan rows differ')
        check(plan['accepted_source_compilations'] == plan['accepted_object_replays'] == 0, 'Original accepted re-execution credit differs')
        check(plan['tools']['lean_sha256'] == LEAN_SHA and plan['tools']['checker_sha256'] == CHECKER_SHA, 'Original tool hashes differ')
        check(gate['status'] == 'FAILED_INDIVIDUAL_RESULTS_PRESERVED' and gate['accepted_object_pairs_unchanged'] == 289, 'Original failed-gate status differs')
        check(gate['new_objects_checked'] == 9 and gate['endpoint_audits_checked'] == 17, 'Original new acceptance counts differ')
        check(gate['accepted_dependency_compilations_in_this_gate'] == gate['accepted_dependency_replays'] == 0, 'Original dependency execution differs')
        check(gate['plan_sha256'] == cohort['files']['plan.json']['sha256'] and gate['intake_receipt_sha256'] == cohort['files']['intake.json']['sha256'], 'Original gate/plan/intake binding differs')
        targets = manifest['targets']
        check(len(targets) == len(gate['targets']) == 18 and sum(len(r['endpoints']) for r in targets) == 33, 'Original18/33 target scope differs')
        reg = registry[cohort['registry_key']]
        check(reg['modules'] == [r['module'] for r in targets], 'Original registry module order differs')
        check(reg['endpoint_modules'] == {e:r['module'] for r in targets for e in r['endpoints']}, 'Original endpoint ownership differs')
        check(reg['endpoints'] == [e for r in targets for e in r['endpoints']], 'Original registry endpoints differ')
        tree = current('source_tree_binding.json')
        check(tree['source_commit'] == plan['source_commit'] and tree['actual_tree'] == plan['source_tree'], 'Original immutable source-tree binding differs')
        check(tree['frozen_file_count'] == 140 and tree['frozen_utf8_bytes'] == 1316214, 'Original source140 scope differs')
        publication_names, publication_bytes = [], 0
        prefix = tree['source_prefix'] + '/'
        for r in tree['actual_tree_file_readbacks']:
            check(r['path'].startswith(prefix) and r['exact'] is True, 'Original actual-tree entry differs')
            name = 'source_publication/' + r['path'][len(prefix):]
            p = cohort['files'][name]
            raw = read(p['member'])
            check(digest(raw) == r['source_sha256'] == p['sha256'] and len(raw) == r['utf8_bytes'] == p['bytes'], 'Original source140 bytes differ')
            check(hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == r['git_blob_sha'], 'Original Git blob identity differs')
            publication_names.append(name); publication_bytes += len(raw)
        check(len(set(publication_names)) == 140 and publication_bytes == 1316214, 'Source140 completeness differs')
        check(set(publication_names) == {n for n in cohort['files'] if n.startswith('source_publication/')}, 'Source140 actual member set differs')
        control_names = {v['member'] for v in cohort['files'].values() if v['member'].startswith('published_controls/')}
        check(len(control_names) == 31 and sum(n.startswith('published_controls/peer_review/') for n in control_names) == 6 and sum(n.startswith('published_controls/preflight_history/') for n in control_names) == 15, 'Original controls/peer/history coverage differs')
        static = current('actual_hosted_static_validation.json')
        check(static['status'] == 'PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE' and static['proof_execution'] is False, 'Original hosted static result differs')
        check(all(static[k] == 0 for k in ['prepare_calls', 'read_intake_calls', 'artifact_downloads', 'subprocess_calls']), 'Original hosted static execution scope differs')
        check([static[k] for k in ['input_files','source_files','intake_files','accepted_pairs','new_modules','endpoints']] == [227,140,80,289,18,33], 'Original hosted static counts differ')
        available = {r['module'] for r in original289}
        accepted_rows = [project(r) for r in original289]
        all_target_names = set(available)
        root = plan['work'] + '/'
        def rel(value):
            check(value.startswith(root), 'Original absolute path escapes run root')
            name = value[len(root):]
            safe(name)
            return name
        for row, record in zip(targets, gate['targets']):
            name = row['module']
            check(name not in all_target_names, 'Target duplicates accepted/previous module')
            check(all(not d.startswith('P196.') or d in all_target_names for d in row['imports']), 'Original target import order differs')
            all_target_names.add(name)
            check(all(record[k] == row[k] for k in ['module','source_sha256','endpoints']), 'Original target record binding differs')
            source_member = 'lean/' + row['target_source_path']
            source = read(source_member)
            check(digest(source) == row['source_sha256'] and len(source) == row['source_utf8_bytes'], 'Original target source differs')
            check(imports(source) == row['imports'], 'Original target source imports differ')
            published = read(cohort['files']['source_publication/' + row['source_path']]['member'])
            check(published == source, 'Original target differs from immutable publication bytes')
            missing = [d for d in row['imports'] if d.startswith('P196.') and d not in available]
            if record['status'] == 'BLOCKED_MISSING_ACCEPTED_IMPORTS':
                check(missing == record['missing_imports'] and missing and 'builder_receipt' not in record, 'Blocked target record differs')
                blocked_records.append(name)
                continue
            check(not missing, 'Attempted original target lacks accepted dependencies')
            receipt_member = rel(record['builder_receipt'])
            raw_receipt = read(receipt_member)
            check(digest(raw_receipt) == record['builder_receipt_sha256'], 'Original builder receipt differs')
            built = json.loads(raw_receipt)
            check(built['module'] == name and built['source_sha256'] == row['source_sha256'] and built['source_unchanged'] is True, 'Original source receipt binding differs')
            check(built['lean_sha256'] == LEAN_SHA and built['checker_sha256'] == CHECKER_SHA, 'Original receipt tool binding differs')
            check(read(rel(built['source_snapshot'])) == source, 'Original builder source snapshot differs')
            step_logs = {}
            for step in built['steps']:
                raw = read(rel(step['log']))
                check(digest(raw) == step['log_sha256'], 'Original build/replay log differs')
                step_logs[step['name']] = raw
            if record['status'] == 'FAILED_NOT_ACCEPTED':
                check(built['passed'] is False and any(s['exit_code'] != 0 for s in built['steps']), 'Failed target acceptance distinction differs')
                failure_records.append({'module':name, 'receipt_sha256':digest(raw_receipt), 'steps':built['steps']})
                continue
            check(record['status'] == 'PASSED' and built['passed'] is True and built['axiom_audit_passed'] is True, 'Original accepted status differs')
            check([s['name'] for s in built['steps']] == ['compile','official_kernel_replay'] and all(s['exit_code'] == 0 for s in built['steps']), 'Original compile/replay success differs')
            check(built['olean_sha256'] == record['object_sha256'], 'Original replayed object binding differs')
            compile_step, replay_step = built['steps']
            check(compile_step['command'][1:3] == ['-j1','-o'] and compile_step['command'][-1] == built['source'], 'Original compile command differs')
            check(replay_step['command'][-1] == name and replay_step['command'][0].endswith('/lean4checker'), 'Original official replay command differs')
            check(set(built['axioms']) == set(row['endpoints']) and all(set(v) <= ALLOW_AXIOMS for v in built['axioms'].values()), 'Original compile axiom scope differs')
            check(axioms(step_logs['compile']) == built['axioms'], 'Original printed compile axioms differ')
            audit_record = record['imported_endpoint_audit']
            audit_source = ('import ' + name + '\n' + ''.join('#print axioms ' + e + '\n' for e in row['endpoints'])).encode()
            check(read(rel(audit_record['command'][-1])) == audit_source, 'Original import-audit source differs')
            audit_log = read(rel(audit_record['log']))
            check(digest(audit_log) == audit_record['log_sha256'] and audit_record['exit_code'] == 0 and audit_record['error_class'] is None, 'Original import audit result differs')
            check(axioms(audit_log) == record['imported_endpoint_axioms'] == built['axioms'], 'Original imported endpoint axioms differ')
            accepted_rows.append({'imports':row['imports'], 'module':name, 'object_sha256':record['object_sha256'], 'source_sha256':row['source_sha256']})
            available.add(name)
            success_records.append({'module':name,'receipt_sha256':digest(raw_receipt),'source_sha256':row['source_sha256'],'object_sha256':record['object_sha256'],'endpoint_count':len(row['endpoints']),'imported_audit_log_sha256':digest(audit_log)})
            endpoint_count += len(row['endpoints'])
        check([r['module'] for r in success_records] == cohort['passed'], 'Original nine success list differs')
        check([r['module'] for r in failure_records] == cohort['failed'] == gate['failed_modules'], 'Original three failure list differs')
        check(blocked_records == cohort['blocked'] == gate['blocked_modules'], 'Original six blocked list differs')
        check(len(success_records) == 9 and len(failure_records) == 3 and len(blocked_records) == 6 and endpoint_count == 17, 'Original terminal partition/counts differ')
        check(core['pairs'] == accepted_rows and len(accepted_rows) == 298, 'Independently derived exact298 core differs')
        check(core['whole_original_gate_passed'] is False and core['previous_accepted_count'] == 289 and core['individual_passes'] == 9 and core['individual_endpoint_audits'] == 17, 'Core historical acceptance semantics differ')
        check([r['module'] for r in bindings['accepted_new_modules']] == cohort['passed'], 'Preserved accepted9 bindings differ')
        for b,r in zip(bindings['accepted_new_modules'], success_records):
            check(all(b[k] == r[k] for k in ['module','receipt_sha256','source_sha256','object_sha256','imported_audit_log_sha256']), 'Preserved accepted9 receipt tuple differs')
        check([{'module':r['module'],'receipt_sha256':r['receipt_sha256'],'steps':r['steps']} for r in failure_records] == [{k:r[k] for k in ['module','receipt_sha256','steps']} for r in bindings['failed_modules']], 'Preserved failed receipt histories differ')
        seen, source_bytes, object_bytes = set(), 0, 0
        for row in accepted_rows:
            name = row['module']
            check(name not in seen and all(not d.startswith('P196.') or d in seen for d in row['imports']), 'Accepted298 duplicate/import order differs')
            source = read('lean/' + name.replace('.', '/') + '.lean')
            obj = read('lean/' + name.replace('.', '/') + '.olean')
            check(digest(source) == row['source_sha256'] and digest(obj) == row['object_sha256'], 'Accepted298 source/object bytes differ: ' + name)
            check(imports(source) == row['imports'], 'Accepted298 actual imports differ: ' + name)
            seen.add(name); source_bytes += len(source); object_bytes += len(obj)
        check(not (set(cohort['failed']) | set(cohort['blocked'])) & seen, 'Failed/blocked module entered accepted298')
        pairs_canonical = digest(canonical(sorted(accepted_rows, key=lambda r:r['module'])))
        check(pairs_canonical == expected['pairs_canonical_sha256'], 'Root-independent canonical298 digest differs')
    py_files = {n:ast.parse((FROZEN/n).read_text()) for n in before if n.endswith('.py')}
    check(len(py_files) == 20, 'Frozen Python inventory differs')
    current_source = (FROZEN/'intake_reuse298.py').read_text()
    current_defs = source_functions(current_source)
    old_source = (FROZEN/'prior289/intake_reuse289.py').read_text()
    old_defs = source_functions(old_source)
    scope_only = ['prepare','read_intake','check_context']
    def normalize(text):
        return text.replace('298','COUNT').replace('289','COUNT').replace('completion18','COHORT').replace('completion13','COHORT')
    for name in scope_only:
        check(ast.dump(ast.parse(normalize(ast.get_source_segment(current_source,current_defs[name]))),include_attributes=False) == ast.dump(ast.parse(normalize(ast.get_source_segment(old_source,old_defs[name]))),include_attributes=False), 'Preparation safety function changed beyond count/cohort names: ' + name)
    forbidden_calls = {'subprocess.run','subprocess.Popen','os.system','os.execv','os.execve','eval','exec','compile','gate_targets','build_module','verify_module'}
    reachable, queue = set(), ['prepare','read_intake']
    calls = set()
    while queue:
        name = queue.pop()
        if name in reachable: continue
        reachable.add(name)
        for node in ast.walk(current_defs[name]):
            if isinstance(node,ast.Call):
                called = call_name(node.func);calls.add(called)
                check(called not in forbidden_calls and not called.startswith('subprocess.'), 'Forbidden execution call in current preparation graph: ' + called)
                if called in current_defs: queue.append(called)
    check('base289.accepted_rows' in calls and 'history_helpers.validate_record' in calls, 'Expected unchanged history validation boundary differs')
    # Inherited validation helpers are pinned to the reviewed prior80 bytes; they are not imported.
    after = {p.relative_to(FROZEN).as_posix(): {'bytes':p.stat().st_size,'sha256':file_digest(p)} for p in sorted(FROZEN.rglob('*')) if p.is_file()}
    check(before == after, 'Frozen inputs changed during independent validation')
    check(not ATTEMPTS, 'Forbidden external action attempted')
    result = {
        'schema':'p196-exact298-independent-data-validation/v1',
        'status':'PASS_DATA_BYTES_RECEIPTS_AND_STATIC_PREPARATION_REVIEW',
        'reviewer':'left_cap_formalization',
        'validator_sha256':file_digest(Path(__file__)),
        'root_expected_sha256':file_digest(EXPECTED),
        'frozen_files':89,'frozen_files_unchanged':True,'frozen_file_pins':before,
        'prior80_canonical_sha256':prior_canonical,
        'artifact':{'id':17803468634,'bytes':ARTIFACT.stat().st_size,'sha256':artifact_sha,'zip_members':1749,'crc_passed':True},
        'prior_history_members':723,'current_cohort_evidence_files':182,'source_publication_files':140,'source_publication_bytes':1316214,
        'original_controls':31,'original_peer_reviews':6,'original_preflight_history_files':15,
        'root_original_receipts_checked':17,'original_gate_status':'FAILED_INDIVIDUAL_RESULTS_PRESERVED',
        'accepted_previous':289,'accepted_additions':9,'accepted_total':298,'original_imported_endpoint_audits':endpoint_count,
        'original_failed':failure_records,'original_blocked':blocked_records,'accepted_addition_bindings':success_records,
        'all_accepted_source_bytes':source_bytes,'all_accepted_object_bytes':object_bytes,'all_accepted_actual_imports_match':True,
        'pairs_canonical_sha256':pairs_canonical,'python_ast_files':20,
        'scope_only_preparation_functions':scope_only,'current_preparation_functions_statically_visited':sorted(reachable),
        'inherited_boundary':'Exact prior80 bytes retained; reviewed inherited validation functions are data-only. No intake code was imported or called.',
        'prepare_calls':0,'read_intake_calls':0,'compiler_calls':0,'checker_calls':0,'endpoint_audits_executed':0,'numerical_or_cap_queries':0,
        'network_calls':0,'artifact_downloads':0,'subprocess_attempts':ATTEMPTS,'accepted_objects_copied':0,
        'new_mathematical_credit':False,'native_intake_roundtrip':'NOT_EXECUTED',
        'elapsed_seconds':round(time.time()-started,6)
    }
    OUTPUT.mkdir(parents=True,exist_ok=True)
    (OUTPUT/'validation.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:result[k] for k in ['status','frozen_files','accepted_total','original_imported_endpoint_audits','pairs_canonical_sha256','elapsed_seconds']}))

if __name__ == '__main__':
    main()
