"""Compile and independently replay a new P196 module in this private closure."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import resource
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
RUNTIME = Path('/workspace/scratch/3bf3583add39/p196_runtime/installed')
LEAN = RUNTIME / 'lean-4.19.0-linux/bin/lean'
CHECKER = RUNTIME / 'bin/lean4checker'
ENV = dict(os.environ, LEAN_PATH=str(ROOT),
           LEAN_SYSROOT=str(RUNTIME / 'lean-4.19.0-linux'), LEAN_NUM_THREADS='1')

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def atomic_json(path, value):
    with tempfile.NamedTemporaryFile("w", dir=path.parent, prefix=".receipt_", delete=False) as f:
        json.dump(value, f, indent=2)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
        staged = Path(f.name)
    os.replace(staged, path)

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
    allowed = sorted(os.sched_getaffinity(0))
    slot = int(os.environ.get('P196_BUILD_CPU_SLOT', '8')) % len(allowed)
    os.sched_setaffinity(0, {allowed[slot]})

def build(module):
    source = ROOT / (module.replace('.', '/') + '.lean')
    if not source.exists():
        raise FileNotFoundError(source)
    out = ROOT / 'verification' / module.replace('.', '_')
    out.mkdir(parents=True, exist_ok=True)
    run_id = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
    run_dir = out / run_id
    run_dir.mkdir()
    (run_dir / 'source.lean').write_bytes(source.read_bytes())
    rec = {'module': module, 'source': str(source), 'source_sha256': sha(source),
           'source_snapshot': str(run_dir / 'source.lean'),
           'started_utc': run_id, 'lean_sha256': sha(LEAN),
           'checker_sha256': sha(CHECKER), 'steps': [], 'passed': False}
    for step, cmd in [
        ('compile', [str(LEAN), '-j1', '-o', str(source.with_suffix('.olean')), str(source)]),
        ('official_kernel_replay', [str(CHECKER), module])
    ]:
        log = run_dir / (step + '.log')
        started = time.monotonic()
        try:
            with log.open('w') as f:
                result = subprocess.run(cmd, cwd=ROOT, env=ENV,
                                        stdout=f, stderr=subprocess.STDOUT,
                                        preexec_fn=limits, timeout=1200)
            code = result.returncode
        except subprocess.TimeoutExpired:
            code = 'WALL_TIMEOUT_1200'
        rec['steps'].append({'name': step, 'command': cmd, 'exit_code': code,
                             'seconds': time.monotonic()-started,
                             'maxrss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                             'log': str(log), 'log_sha256': sha(log)})
        rec['source_unchanged'] = sha(source) == rec['source_sha256']
        if source.with_suffix('.olean').exists():
            rec['olean_sha256'] = sha(source.with_suffix('.olean'))
        atomic_json(run_dir / 'receipt.json', rec)
        print(json.dumps({'module': module, **rec['steps'][-1]}), flush=True)
        if code or not rec['source_unchanged']:
            print(log.read_text()[-18000:], flush=True)
            raise SystemExit(1)
    text = (run_dir / 'compile.log').read_text()
    rec['axioms'] = {n: [x.strip() for x in a.split(',') if x.strip()]
                     for n, a in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", text)}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        rec['axioms'][name] = []
    rec['axiom_audit_passed'] = bool(rec['axioms']) and all(
        set(a) <= {'propext', 'Classical.choice', 'Quot.sound'}
        for a in rec['axioms'].values())
    rec['passed'] = rec['axiom_audit_passed']
    atomic_json(run_dir / 'receipt.json', rec)
    atomic_json(out / 'latest.json', {'receipt': str(run_dir / 'receipt.json'),
                                     'passed': rec['passed']})
    print(json.dumps({'module': module, 'passed': rec['passed'],
                      'receipt': str(run_dir / 'receipt.json'), 'axioms': rec['axioms']}), flush=True)
    if not rec['passed']:
        raise SystemExit('Include #print axioms for the registered theorem endpoints.')

for module in sys.argv[1:]:
    build(module)
