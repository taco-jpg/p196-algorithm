from pathlib import Path
import hashlib, json, os, re, resource, subprocess, time

ROOT = Path(__file__).resolve().parent
MODULE = 'Query22C0HighPairEleventhScalar'
TOOLCHAIN = Path('/workspace/scratch/075963184f49/manager88_k1_loaded11_gate/runtime/toolchain/bin')
LEAN = TOOLCHAIN / 'lean'
CHECKER = Path('/workspace/scratch/075963184f49/manager88_k1_loaded11_gate/runtime/checker/.lake/build/bin/lean4checker')
LIMITS = {'address_space_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1210, 'threads': 1}

def identity(path):
    raw = Path(path).read_bytes()
    return {'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}

def save(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')

def constrain():
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS['address_space_bytes'], LIMITS['address_space_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS['cpu_seconds'], LIMITS['cpu_seconds']))

source = ROOT / (MODULE + '.lean')
obj = ROOT / (MODULE + '.olean')
raw = source.read_text()
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', raw)
assert identity(LEAN)['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert identity(CHECKER)['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
snapshot = ROOT / 'SOURCE01.lean.txt'
assert not snapshot.exists(), 'Original source attempt already reserved; inspect existing evidence.'
snapshot.write_text(raw)
audit = ROOT / 'AuditScalar.lean'
audit.write_text('import ' + MODULE + '\n\n' + '\n'.join(line for line in raw.splitlines() if line.startswith('#print axioms ')) + '\n')
env = dict(os.environ)
env['LEAN_PATH'] = str(ROOT)
env['PATH'] = str(TOOLCHAIN) + os.pathsep + env.get('PATH', '')
commands = [
    ('SOURCE01_NATIVE', [str(LEAN), '-j1', '-o', str(obj), str(source)]),
    ('OFFICIAL_REPLAY', [str(CHECKER), MODULE]),
    ('IMPORTED_AUDIT', [str(LEAN), '-j1', str(audit)]),
]
results = []
for phase, command in commands:
    intent_path = ROOT / (phase + '_INTENT.json')
    assert not intent_path.exists(), 'Original action already reserved: ' + phase
    before = identity(obj) if obj.exists() else None
    intent = {'status': 'ORIGINAL_CALL_ENTERED', 'original_calls': 1, 'source': identity(source),
              'command': command, 'cwd': str(ROOT), 'LEAN_PATH': str(ROOT),
              'compiler': identity(LEAN), 'checker': identity(CHECKER),
              'object_before': before, 'limits': LIMITS}
    save(intent_path, intent)
    log_path = ROOT / (phase + '.log')
    start = time.monotonic()
    timed_out = False
    with log_path.open('wb') as output:
        try:
            completed = subprocess.run(command, cwd=ROOT, env=env, stdout=output, stderr=subprocess.STDOUT,
                                       timeout=LIMITS['wall_seconds'], preexec_fn=constrain)
            code = completed.returncode
        except subprocess.TimeoutExpired:
            code = None
            timed_out = True
    after = identity(obj) if obj.exists() else None
    result = dict(intent, status='TIMEOUT_UNDECIDED' if timed_out else 'RETURNED',
                  exit_code=code, seconds=time.monotonic()-start, log=identity(log_path), object=after)
    save(ROOT / (phase + '_RESULT.json'), result)
    results.append(result)
    print(json.dumps({'phase': phase, 'exit': code, 'seconds': result['seconds'], 'object': after}), flush=True)
    if code != 0:
        print(log_path.read_text(), flush=True)
        raise SystemExit(1)
    assert after and after['bytes'] <= 33554432
    if phase != 'SOURCE01_NATIVE':
        assert before == after, 'Object changed during verification.'
    assert identity(source) == intent['source']
save(ROOT / 'VERIFICATION.json', {'status': 'PASS_STRICT_REPLAY_IMPORTED_AUDIT', 'module': MODULE,
                                'source': identity(source), 'object': identity(obj), 'results': results})
print((ROOT / 'IMPORTED_AUDIT.log').read_text(), flush=True)
