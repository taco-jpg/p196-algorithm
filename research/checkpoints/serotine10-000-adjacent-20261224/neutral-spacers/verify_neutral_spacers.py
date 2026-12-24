#!/usr/bin/env python3
"""Run one exact new module under a recorded, live shared native slot."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import resource
import shutil
import signal
import subprocess
import time
import zipfile

parser = argparse.ArgumentParser()
parser.add_argument('module', choices=['NeutralSmallSpacers'])
parser.add_argument('--slot-receipt', required=True)
args = parser.parse_args()
slot = json.loads(Path(args.slot_receipt).read_text())
assert re.fullmatch(r'p196-shared-native-gate-\d{3}', slot['taskId'])
assert slot['agentNumber'] == 25
assert slot['status'] == 'active' and slot['expiresAt'] > int(time.time() * 1000)

repo = Path('/workspace/scratch/8614d5bda595/p196')
packet = repo / 'research/checkpoints/serotine10-000-adjacent-20261224/neutral-spacers'
runtime = Path('/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin')
lake = str(runtime / 'lake')
checker = '/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker'
scratch = Path('/tmp/p196-neutral-r25/neutral-spacers')
module = 'P196.Actual196NongrowthAdjacency.' + args.module
source = scratch / ('P196/Actual196NongrowthAdjacency/' + args.module + '.lean')
source.parent.mkdir(parents=True, exist_ok=True)
shutil.copyfile(packet / (args.module + '.lean.txt'), source)
obj = repo / ('lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/' + args.module + '.olean')
out = packet / args.module
out.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_NUM_THREADS='1')
env['PATH'] = str(runtime) + os.pathsep + env.get('PATH', '')
names = ['nine_edge_fixed_of_zero_side', 'low_flank_nine_chain_stationary',
        'nine_chain_low_flank_stationary', 'small_flanks_with_nine_spacers_impossible',
        'zero_nine_fourteen_nine_zero_flanks_pass', 'zero_nine_fourteen_nine_zero_no_shared_path',
        'two_nongrowth_profile_neutral_small_flanks',
        'canonical_three_nongrowth_neutral_small_flanks',
        'actual196_three_nongrowth_neutral_small_flanks',
        'actual196_neutral_small_flanks_exclude_palindrome',
        'nine_twelve_nine_impossible', 'four_nine_twelve_nine_four_flanks_pass',
        'two_nongrowth_profile_no_nine_twelve_nine',
        'actual196_nine_twelve_nine_excludes_palindrome']

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None

def run(label, command):
    attempt = 1
    while (out / f'{label}-{attempt:02}.json').exists():
        attempt += 1
    stem = f'{label}-{attempt:02}'
    log = out / (stem + '.log')
    snapshot = out / (stem + '-source.lean.txt')
    shutil.copyfile(source, snapshot)
    before = sha(obj)
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
        resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
    started = time.monotonic()
    timed_out = False
    with log.open('wb') as output:
        process = subprocess.Popen(command, cwd=repo / 'lean', env=env,
            stdout=output, stderr=subprocess.STDOUT, preexec_fn=limits,
            start_new_session=True)
        try:
            code = process.wait(timeout=1200)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGTERM)
            try:
                code = process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                code = process.wait()
    receipt = {
        'command': command, 'cwd': str(repo / 'lean'), 'exit_code': code,
        'wall_timeout': timed_out, 'owned_process_pid': process.pid,
        'seconds': time.monotonic() - started, 'source_sha256': sha(source),
        'object_before': before, 'object_after': sha(obj),
        'source_snapshot': str(snapshot.relative_to(packet)),
        'log': str(log.relative_to(packet)), 'slot': slot,
        'memory_limit_bytes': 8 * 1024**3, 'cpu_seconds': 1200,
        'maxrss_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    }
    if label != 'strict':
        receipt['same_object'] = before == sha(obj)
    (out / (stem + '.json')).write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'module': args.module, 'receipt': stem + '.json',
                      'exit_code': code, 'seconds': receipt['seconds']}), flush=True)
    print(log.read_text(), flush=True)
    if code or timed_out:
        raise SystemExit(code or 124)
    return receipt

strict = run('strict', [lake, 'env', 'lean', '-j1', '--root=' + str(scratch),
             '-DwarningAsError=true', '-o', str(obj), str(source)])
replay = run('official-replay', [lake, 'env', checker, '-v', module])
audit = scratch / (args.module + 'ImportedAudit.lean')
audit.write_text('import ' + module + '\n' + ''.join(
    '#print axioms P196.Actual196NongrowthAdjacency.' + name + '\n' for name in names))
shutil.copyfile(audit, out / (audit.name + '.txt'))
checked = run('imported-audit', [lake, 'env', 'lean', '-j1', '-DwarningAsError=true', str(audit)])
text = (packet / checked['log']).read_text()
inventories = {}
for name, atoms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
    inventories[name] = [x.strip() for x in atoms.split(',') if x.strip()]
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    inventories[name] = []
expected = {'P196.Actual196NongrowthAdjacency.' + name for name in names}
assert set(inventories) == expected
assert all(set(v) <= {'propext', 'Quot.sound', 'Classical.choice'} for v in inventories.values())
assert replay['same_object'] and checked['same_object']
archive = out / 'verified-object.zip'
with zipfile.ZipFile(archive, 'w', zipfile.ZIP_DEFLATED) as z:
    z.write(obj, 'P196/Actual196NongrowthAdjacency/' + args.module + '.olean')
installed = repo / ('lean/P196/Actual196NongrowthAdjacency/' + args.module + '.lean')
if installed.exists():
    assert sha(installed) == sha(source)
else:
    shutil.copyfile(source, installed)
dependency_names = ['Basic', 'NineRuns', 'SmallFlankObstruction', 'Profiles']
record = {
    'status': 'STRICT_COMPILE_SAME_OBJECT_OFFICIAL_REPLAY_IMPORTED_AUDIT_PASSED',
    'source_snapshot': '../' + args.module + '.lean.txt', 'source_sha256': sha(source),
    'object_sha256': sha(obj), 'endpoints': inventories,
    'strict': strict, 'replay': replay, 'imported_audit': checked,
    'dependencies': {name: {
        'source_sha256': sha(repo / ('lean/P196/Actual196NongrowthAdjacency/' + name + '.lean')),
        'object_sha256': sha(repo / ('lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/' + name + '.olean'))
    } for name in dependency_names},
    'scope': 'Actual three-nongrowth necessary condition; no P196 verdict',
}
(out / 'VERIFIED.json').write_text(json.dumps(record, indent=2) + '\n')
files = {f.name: {'sha256': sha(f), 'bytes': f.stat().st_size}
         for f in out.iterdir() if f.is_file() and f.name != 'manifest.json'}
files['../' + args.module + '.lean.txt'] = {'sha256': sha(source), 'bytes': source.stat().st_size}
(out / 'manifest.json').write_text(json.dumps({'schema': 1,
    'status': record['status'], 'files': files, 'verification': 'VERIFIED.json'}, indent=2) + '\n')
print('All exact endpoint inventories passed; original object archived.', flush=True)
