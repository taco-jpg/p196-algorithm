#!/usr/bin/env python3
"""Audit existing accepted objects without recompiling their source modules."""
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
LEAN = Path('/workspace/scratch/aaec22e94ece/lean-4.19.0-linux/bin/lean')
CAP = 2 * 1024**3
WALL = 180

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

status_path = ROOT / 'evidence/selected_graph_status.json'
status = json.loads(status_path.read_text())
entries = [x for x in status['selected'] if x['status'] == 'compile_replay_pass']
assert len(entries) == 16
assert [x['block'] for x in entries] == list(range(16))
for e in entries:
    for kind in ('source', 'object'):
        assert digest(ROOT / e[kind + '_path']) == e[kind + '_sha256'], e['module']
    assert e['compile_receipt']['returncode'] == 0
    assert e['replay_receipt']['returncode'] == 0

endpoints = [f"UniformSixRelaxationProbe.StationaryGraphCertificate.LinearBlock{x['start']:06d}.checked" for x in entries]
source = ''.join(f"import P196.UniformSixRelaxationProbe.{x['module']}\n" for x in entries)
source += '\nset_option Elab.async false\n\n'
source += '\n'.join(f'#check {x}\n#print axioms {x}' for x in endpoints) + '\n'
audit_path = OUT / 'AuditFirst16.lean'
audit_path.write_text(source)
command = [str(LEAN), '-j1', '-DwarningAsError=true', str(audit_path)]
env = os.environ.copy()
env['PATH'] = str(LEAN.parent) + ':' + env.get('PATH', '')
env['LEAN_PATH'] = str(ROOT)

def limit():
    resource.setrlimit(resource.RLIMIT_AS, (CAP, CAP))

def sample(pid, elapsed):
    try:
        raw = Path(f'/proc/{pid}/stat').read_text()
        fields = raw[raw.rfind(')')+2:].split()
        states = Path(f'/proc/{pid}/status').read_text().splitlines()
        mem = {line.split(':', 1)[0]: line.split(':', 1)[1].strip()
               for line in states if line.startswith(('VmPeak:', 'VmHWM:', 'VmRSS:'))}
        return dict(elapsed=elapsed, pid=pid, start_ticks=fields[19],
                    user_ticks=fields[11], system_ticks=fields[12], **mem)
    except (OSError, IndexError):
        return dict(elapsed=elapsed, pid=pid, unavailable=True)

receipt = dict(schema='p196-first16-imported-audit-1',
    started_utc=datetime.now(timezone.utc).isoformat(),
    frozen_status_sha256=digest(status_path), audit_source_sha256=digest(audit_path),
    command=command, cwd=str(ROOT), LEAN_PATH=str(ROOT),
    memory_cap_bytes=CAP, timeout_seconds=WALL, endpoints=endpoints,
    input_bindings=entries, accepted_dependency_recompiles=0,
    accepted_dependency_replays=0)
(OUT / 'RUNNING.json').write_text(json.dumps(receipt, indent=2) + '\n')
before = resource.getrusage(resource.RUSAGE_CHILDREN)
started = time.monotonic()
samples = []
timed_out = False
log_path = OUT / 'audit.log'
with log_path.open('wb') as log:
    proc = subprocess.Popen(command, cwd=ROOT, env=env, stdout=log,
                            stderr=subprocess.STDOUT, preexec_fn=limit)
    while True:
        elapsed = time.monotonic() - started
        samples.append(sample(proc.pid, elapsed))
        try:
            code = proc.wait(timeout=min(5, max(0.01, WALL - elapsed)))
            break
        except subprocess.TimeoutExpired:
            if time.monotonic() - started >= WALL:
                timed_out = True
                proc.kill()
                code = proc.wait()
                break
after = resource.getrusage(resource.RUSAGE_CHILDREN)
text = log_path.read_text(errors='replace')
axiom_lines = [line for line in text.splitlines() if 'depends on axioms:' in line or 'does not depend on any axioms' in line]
accepted_lines = []
for endpoint in endpoints:
    matching = [line for line in axiom_lines if f"'{endpoint}'" in line]
    assert len(matching) == 1 if code == 0 else True
    if matching:
        line = matching[0]
        if 'does not depend on any axioms' in line:
            accepted_lines.append(line)
        else:
            names = line.rsplit('[', 1)[-1].rstrip(']').split(', ')
            if set(names) <= {'propext', 'Classical.choice', 'Quot.sound'}:
                accepted_lines.append(line)
unchanged = all(digest(ROOT / e[k+'_path']) == e[k+'_sha256'] for e in entries for k in ('source','object'))
receipt.update(returncode=code, timed_out=timed_out,
    seconds=time.monotonic()-started,
    cpu_user_seconds=after.ru_utime-before.ru_utime,
    cpu_system_seconds=after.ru_stime-before.ru_stime,
    samples=samples, inputs_unchanged=unchanged,
    audit_log_sha256=digest(log_path), axiom_lines=axiom_lines,
    status='PASS' if code == 0 and unchanged and len(accepted_lines)==16 else 'NOT_ACCEPTED')
(OUT / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({k:receipt[k] for k in ['status','returncode','timed_out','seconds','cpu_user_seconds','cpu_system_seconds','inputs_unchanged']}), flush=True)
print(text, flush=True)
