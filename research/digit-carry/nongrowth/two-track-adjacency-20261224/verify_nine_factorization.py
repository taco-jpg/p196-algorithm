#!/usr/bin/env python3
"""Exact strict compile, same-object replay and imported endpoint audit."""
from pathlib import Path
import hashlib
import json
import os
import resource
import shutil
import subprocess
import time

repo = Path('/workspace/scratch/8614d5bda595/p196')
checkpoint = repo / 'research/checkpoints/serotine10-000-adjacent-20261224'
out = checkpoint / 'factorization'
out.mkdir(exist_ok=True)
runtime = Path('/tmp/p196-lean-runtime-8614/lean-4.19.0-linux/bin')
lake = str(runtime / 'lake')
checker = '/tmp/lean419-r11/lean4checker/.lake/build/bin/lean4checker'
module = 'P196.Actual196NongrowthAdjacency.NineRunFactorization'
source = repo / 'lean/P196/Actual196NongrowthAdjacency/NineRunFactorization.lean'
obj = repo / 'lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/NineRunFactorization.olean'
names = ['nine_chain_expand', 'nine_positive_chain_iff', 'nine_flanks_run_iff']
env = dict(os.environ, LEAN_NUM_THREADS='1')
env['PATH'] = str(runtime) + os.pathsep + env.get('PATH', '')

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None

def run(label, command, gb):
    attempt = 1
    while (out / f'{label}-{attempt:02}.json').exists():
        attempt += 1
    stem = f'{label}-{attempt:02}'
    log = out / (stem + '.log')
    frozen = out / (stem + '-source.lean.txt')
    frozen.write_bytes(source.read_bytes())
    before = sha(obj)
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (gb * 1024**3, gb * 1024**3))
        resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
    started = time.monotonic()
    with log.open('wb') as stream:
        result = subprocess.run(command, cwd=repo / 'lean', env=env,
                                stdout=stream, stderr=subprocess.STDOUT,
                                preexec_fn=limits, timeout=1200)
    record = {
        'command': command, 'cwd': str(repo / 'lean'),
        'source_sha256': sha(source), 'source_snapshot': str(frozen.relative_to(checkpoint)),
        'object_before': before, 'object_after': sha(obj),
        'exit_code': result.returncode, 'seconds': time.monotonic() - started,
        'memory_limit_bytes': gb * 1024**3, 'cpu_seconds': 1200,
        'maxrss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        'log': str(log.relative_to(checkpoint)),
    }
    if label == 'official-replay':
        record['same_object'] = before == sha(obj)
    (out / (stem + '.json')).write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps({'receipt': stem + '.json', 'exit_code': result.returncode,
                      'seconds': record['seconds'], 'source': sha(source),
                      'object': sha(obj)}), flush=True)
    print(log.read_text(), flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    return record

strict = run('strict', [lake, 'env', 'lean', '-j1',
             '--root=' + str(repo / 'lean'), '-DwarningAsError=true',
             '-o', str(obj), str(source)], 8)
replay = run('official-replay', [lake, 'env', checker, '-v', module], 8)
scratch = Path('/tmp/p196-neutral-r25')
scratch.mkdir(exist_ok=True)
audit = scratch / 'NineFactorizationImportedAudit.lean'
audit.write_text('import ' + module + '\n' + ''.join(
    '#print axioms P196.Actual196NongrowthAdjacency.' + name + '\n' for name in names))
audit_snapshot = out / 'NineFactorizationImportedAudit.lean.txt'
shutil.copyfile(audit, audit_snapshot)
checked = run('imported-audit', [lake, 'env', 'lean', '-j1',
              '-DwarningAsError=true', str(audit)], 2)
text = (checkpoint / checked['log']).read_text()
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
inventories = {}
import re
for name, atoms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
    inventories[name] = [x.strip() for x in atoms.split(',') if x.strip()]
expected = {'P196.Actual196NongrowthAdjacency.' + name for name in names}
passed = set(inventories) == expected and all(set(v) <= allowed for v in inventories.values())
if not passed:
    raise SystemExit('Endpoint inventory mismatch; no acceptance manifest emitted.')
manifest = {
    'status': 'STRICT_COMPILE_SAME_OBJECT_OFFICIAL_REPLAY_IMPORTED_AUDIT_PASSED',
    'source_sha256': sha(source), 'object_sha256': sha(obj),
    'audit_source_sha256': sha(audit_snapshot), 'endpoints': inventories,
    'strict': strict, 'replay': replay, 'imported_audit': checked,
    'dependencies': {
        name: {'source': sha(repo / ('lean/P196/Actual196NongrowthAdjacency/' + name + '.lean')),
               'object': sha(repo / ('lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/' + name + '.olean'))}
        for name in ['Basic', 'NineRuns']
    },
    'scope': 'Exact finite relation only; no physical realization or P196 verdict',
}
(out / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print('All three exact endpoint inventories passed.', flush=True)
