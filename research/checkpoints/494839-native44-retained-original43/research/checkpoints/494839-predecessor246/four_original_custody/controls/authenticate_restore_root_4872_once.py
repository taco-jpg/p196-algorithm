from pathlib import Path
import hashlib, json, os, re

ROOT = Path('/workspace/scratch/494839441414')
BASE = ROOT / 'runtime_pending/actual_continuation/fifth_four_direct'
ATT = BASE / 'local_fifth4_attempt01'
E = ATT / 'source_1'
AUTH = BASE / 'SHARED_TRANSPORT_EARLY_AUTHENTICATION.json'
RECEIPT = ROOT / 'runtime_pending/checkpoint245/ROOT_SHARED_TRANSPORT_4872.json'
def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def read(p): return json.loads(p.read_bytes())
def write(p, b):
    with p.open('xb') as f:
        f.write(b); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes() == b
    return pin(b)
checks = []
def ck(name, value):
    checks.append({'check': name, 'pass': bool(value)}); assert value, name

assert not AUTH.exists() and not RECEIPT.exists(), 'reconcile prior partial authentication/copy outcome'
cb = (BASE / 'CONFIG.json').read_bytes(); cfg = json.loads(cb)
ib = (BASE / 'IMPORTS.json').read_bytes(); imports = json.loads(ib)
bb = (ATT / 'BATCH_CONSUMED.json').read_bytes(); batch = json.loads(bb)
rb = (E / 'RESULT.json').read_bytes(); r = json.loads(rb)
intent_raw = (E / 'CONSUMED.json').read_bytes(); intent = json.loads(intent_raw)
tool_raw = (ROOT / 'runtime_cache/OFFICIAL_LEAN_RUNTIME_IDENTITY.json').read_bytes(); tool = json.loads(tool_raw)
subject = cfg['sources'][1]
ck('exact selected physical module', subject['module'] == r['module'] == 'P196.W20ScalarT240.Terminal76ThreeFourSixthTransport')
ck('exact current source', subject['pin'] == r['source'] == pin((E / 'SOURCE.lean.txt').read_bytes()) and r['source']['git_blob'] == '4872e37e9b39ff776232e1e840fdff81a73bc185')
ck('complete consumed batch identity', batch['status'] == 'CONSUMED_BEFORE_FIRST_COMPILER_INVOCATION' and batch['config'] == pin(cb) and batch['hydration'] == pin(ib) and batch['toolchain'] == pin(tool_raw))
ck('complete source consumed identity', r['consumed'] == pin(intent_raw) and intent['status'] == 'CONSUMED_BEFORE_COMPILER_INVOCATION' and intent['batch'] == pin(bb))
ck('one successful completed source process', r['status'] == 'PASS' and r['returncode'] == 0 and r['compiler_invocations'] == 1 and r['termination'] is None and r['launch_error'] is None)
ck('fixed original limits', r['limits'] == cfg['limits'] == {'wall_seconds_per_source': 1200, 'address_space_bytes': 6442450944, 'threads': 1})
ck('exact executable and command', r['command'] == intent['command'] and r['cwd'] == intent['cwd'] and r['command'][1] == '-j1' and pin(Path(r['command'][0]).read_bytes()) == tool['executable'] == intent['executable'] == batch['executable'])
ck('exact original output', pin((E / 'STDOUT.txt').read_bytes()) == r['stdout'] and pin((E / 'STDERR.txt').read_bytes()) == r['stderr'])
audits = [{'declaration': m.group(1), 'axioms': [x.strip() for x in (m.group(2) or '').split(',') if x.strip()]}
          for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", (E / 'STDOUT.txt').read_text(), re.S)]
ck('three exact audit names and observations', audits == r['printed_axioms'] and len(audits) == 3 and [x['declaration'] for x in audits] == subject['prints'])
ck('standard axioms only', all(set(x['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'} for x in audits) and r['standard_axioms_only'] and r['print_names_exact'])
ck('raw object complete and read only', r['adoptable_object'] and pin(Path(r['object_path']).read_bytes()) == r['object'] and Path(r['object_path']).stat().st_mode & 0o222 == 0)
ck('retained original compressed identity', pin(Path(r['compressed_path']).read_bytes()) == r['compressed'])
ck('no original replay', r['old_source_replays'] == r['original_endpoint_requests'] == 0)
ck('all37 unique original imports', len(imports['installed']) == len({x['module'] for x in imports['installed']}) == 37)
for row in imports['installed']:
    p = Path(row['path']); q = ATT / 'objects' / Path(*row['module'].split('.')).with_suffix('.olean')
    ck('unchanged original ' + row['module'], pin(p.read_bytes()) == row['object'] == pin(q.read_bytes()) and p.stat().st_mode & 0o222 == q.stat().st_mode & 0o222 == 0)
projection = read(BASE / 'PROJECTION.json'); graph = projection['complete_import_map']
ck('exact direct source imports', re.findall(r'^import (\S+)', (E / 'SOURCE.lean.txt').read_text(), re.M) == graph[r['module']])
seen, order = set(), []
def visit(module):
    if module == 'Std' or module in seen: return
    for dep in graph[module]: visit(dep)
    seen.add(module); order.append(module)
visit(r['module'])
ck('minimal seven-module installed cone', len(order) == 7 and order[-1] == r['module'])
by = {x['module']: x for x in imports['installed']}
by[r['module']] = {'module': r['module'], 'source': r['source'], 'object': r['object'], 'path': r['object_path'],
                    'process': pin(rb), 'stdout': r['stdout'], 'read_only': True}
records = []; copied = 0
for module in order:
    row = by[module]; source = Path(row['path']); data = source.read_bytes()
    ck('selected raw identity ' + module, pin(data) == row['object'])
    target = ROOT / 'root_pending/checkpoint235/native/objects' / Path(*module.split('.')).with_suffix('.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    prior_mode = target.stat().st_mode & 0o777 if target.exists() else None
    action = 'EXACT_EXISTING_ORIGINAL_REUSED'
    if not target.exists():
        write(target, data); os.chmod(target, 0o444); copied += 1; action = 'EXACT_ORIGINAL_COPIED_READ_ONLY'
    ck('Root exact copy and preserved mode ' + module, pin(target.read_bytes()) == row['object'] and target.stat().st_mode & 0o777 == (prior_mode if prior_mode is not None else 0o444))
    records.append({'original': row, 'path': str(target), 'action': action, 'before_mode': prior_mode, 'after_mode': target.stat().st_mode & 0o777})
auth = {'schema': 'p196-shared-transport-independent-source-authentication-v1', 'status': 'ONE_COMPLETED_ORIGINAL_ACCEPTED_GLOBAL_BATCH_STILL_SEPARATE',
        'source': r['source'], 'module': r['module'], 'source_result': pin(rb), 'source_consumed': pin(intent_raw),
        'batch_consumed': pin(bb), 'scope': {'selected_completed_sources': 1, 'source_audits': 3, 'original_imports_checked': 37, 'root_installed_cone': 7},
        'process': {k: r[k] for k in ['command', 'cwd', 'lean_path', 'elapsed_seconds', 'returncode', 'termination', 'launch_error', 'limits', 'compiler_invocations']},
        'stdout': r['stdout'], 'stderr': r['stderr'], 'printed_axioms': audits, 'object': r['object'], 'compressed': r['compressed'],
        'checks': checks, 'pass_checks': len(checks), 'fail_checks': 0, 'global_batch_verdict': 'NOT_INFERRED',
        'running_source_touched': False, 'native_invocations_in_authentication': 0, 'original_endpoint_requests': 0,
        'canonical_ledger_adoption': False}
ap = write(AUTH, (json.dumps(auth, indent=2) + '\n').encode())
accepted = {**by[r['module']], 'path': records[-1]['path'], 'authentication': ap,
            'qualification': 'ONE_ORIGINAL_SOURCE_PROCESS_AXIOMS_PASS_RAW_VERIFIED_RESTORE_ONLY',
            'whole_batch_authentication': 'PENDING_SEPARATE_RECORD', 'compressed': r['compressed'], 'compressed_path': r['compressed_path']}
receipt = {'schema': 'p196-root-shared-transport-early-copy-v1', 'status': 'SEVEN_EXACT_ORIGINALS_SHARED_TRANSPORT_ACCEPTED',
           'authentication': ap, 'accepted_original': accepted, 'records': records, 'dependency_order': order,
           'complete_import_map': {m: graph[m] for m in order}, 'copied': copied,
           'compiler_invocations': 0, 'original_endpoint_requests': 0, 'accepted_replays': 0}
rp = write(RECEIPT, (json.dumps(receipt, indent=2) + '\n').encode())
print(json.dumps({'authentication': ap, 'checks': len(checks), 'Root_receipt': rp,
                  'accepted_original': accepted, 'copied': copied, 'global_verdict': 'NOT_INFERRED'}))
