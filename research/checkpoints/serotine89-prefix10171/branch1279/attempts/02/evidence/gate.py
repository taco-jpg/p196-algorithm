#!/usr/bin/env python3
"""One bounded target-only Lean gate. Existing P196 imports are never rebuilt."""
import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import tarfile
import time
import urllib.request

def sha(data):
    return hashlib.sha256(data).hexdigest()

def write_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')

def git_blob(blob):
    request = urllib.request.Request(
        'https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/' + blob,
        headers={'Authorization': 'Bearer ' + os.environ['GITHUB_TOKEN'],
                 'Accept': 'application/vnd.github+json', 'User-Agent': 'p196-r89-gate'})
    with urllib.request.urlopen(request, timeout=60) as response:
        data = json.load(response)
    assert data['sha'] == blob and data['encoding'] == 'base64'
    body = base64.b64decode(data['content'])
    identity = hashlib.sha1(b'blob ' + str(len(body)).encode() + b'\0' + body).hexdigest()
    assert identity == blob
    return body

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--work', type=Path, required=True)
parser.add_argument('--checker', type=Path, required=True)
parser.add_argument('--lean', type=Path, required=True)
args = parser.parse_args()
args.lean = args.lean.resolve(strict=True)
args.checker = args.checker.resolve(strict=True)
packet = Path(__file__).resolve().parent
plan_raw = (packet / 'gate-plan.json').read_bytes()
plan = json.loads(plan_raw)
assert not args.work.exists()
args.work.mkdir(parents=True)
work = args.work.resolve()
sources, objects, evidence = work/'sources', work/'objects', work/'evidence'
for directory in [sources, objects, evidence]:
    directory.mkdir()
shutil.copy2(__file__, evidence/'gate.py')
shutil.copy2(packet/'gate-plan.json', evidence/'gate-plan.json')
summary = {'status': 'INCOMPLETE', 'scope': 'TARGET_ONLY', 'native_processes': 0,
           'dependency_rebuilds': 0, 'dependency_replays': 0, 'targets': [],
           'plan_sha256': sha(plan_raw), 'source_commit': os.environ.get('GITHUB_SHA')}
write_json(evidence/'summary.json', summary)

parts = []
for part in plan['carrier']['parts']:
    body = git_blob(part['blob'])
    assert len(body) == part['bytes'] and sha(body) == part['sha256']
    parts.append(base64.b64decode(body, validate=True))
archive = b''.join(parts)
assert len(archive) == plan['carrier']['archive_bytes']
assert sha(archive) == plan['carrier']['archive_sha256']
dependency = plan['dependency']
selected = {}
with tarfile.open(fileobj=io.BytesIO(archive), mode='r:gz') as tar:
    for member in tar:
        if member.name not in dependency['members']:
            continue
        assert member.isfile() and member.name not in selected
        selected[member.name] = tar.extractfile(member).read()
assert set(selected) == set(dependency['members'])
for name, spec in dependency['members'].items():
    body = selected[name]
    assert sha(body) == spec['sha256']
    destination = (sources if name.endswith('.lean') else objects) / spec['relative']
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(body)
prior = git_blob(plan['prior_report']['blob'])
assert sha(prior) == plan['prior_report']['sha256']
(evidence/'original-92af-report.json').write_bytes(prior)
report = json.loads(prior)
assert report['status'] == 'passed'
assert report['toolchain'] == plan['toolchain']
assert report['phases']['kernel_replay']['status'] == 'passed'
assert report['source_commit'] == '92af573a93dc23479019fd189ca711318fb086a1'
module = dependency['module']
assert report['source_modules_sha256'][module] == dependency['source_sha256']
assert report['phases']['kernel_replay']['accepted_module_keys'][module] == dependency['replay_key']
dep_object = objects/'P196/Foundations/LychrelDigitSums.olean'
dep_trace = objects/'P196/Foundations/LychrelDigitSums.trace'
key = sha(b'leanprover/lean4:v4.19.0' + dep_object.read_bytes() + dep_trace.read_bytes())
assert key == dependency['replay_key']
write_json(evidence/'dependency-intake.json', {'status': 'EXACT_EXISTING_ACCEPTANCE_REUSED',
           'carrier': plan['carrier'], 'dependency': dependency, 'native_invocations': 0})

checker_head = subprocess.check_output(['git', '-C', str(args.checker), 'rev-parse', 'HEAD'], text=True).strip()
assert checker_head == 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
subprocess.run(['git', '-C', str(args.checker), 'diff', '--exit-code', 'HEAD', '--',
                'Main.lean', 'Lean4Checker', 'lean-toolchain', 'lakefile.toml'],
               check=True, capture_output=True)
version = subprocess.check_output([str(args.lean), '--version'], text=True).strip()
assert '4.19.0' in version and '6caaee842e94' in version
assert sha(args.lean.read_bytes()) == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
sysroot = args.lean.parent.parent
runtime_files = [args.lean, sysroot/'lib/lean/libleanshared.so',
                 sysroot/'lib/lean/libleanshared_1.so', sysroot/'lib/lean/libInit_shared.so',
                 args.checker/'Main.lean']
expected_runtime = ['92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023',
                    '2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d',
                    '44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098',
                    '44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098',
                    '7d1b069e43b77bf5963a5e32eb6c706ccf22c31693fe16d56c7d7b3ee65477e4']
assert [sha(f.read_bytes()) for f in runtime_files] == expected_runtime
checker_binary = args.checker/'.lake/build/bin/lean4checker'
assert checker_binary.is_file()
runtime_files.append(checker_binary)
write_json(evidence/'runtime.json', {'version': version, 'checker_commit': checker_head,
           'files': {str(f): sha(f.read_bytes()) for f in runtime_files}})

env = dict(os.environ)
env.pop('GITHUB_TOKEN', None)
env['LEAN_NUM_THREADS'] = '1'
env['LEAN_PATH'] = str(objects) + os.pathsep + str(args.checker/'.lake/build/lib/lean')
started = time.monotonic()

def limits():
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_AS, (2*1024**3, 2*1024**3))
    resource.setrlimit(resource.RLIMIT_STACK, (64*1024**2, 64*1024**2))
    resource.setrlimit(resource.RLIMIT_CPU, (60, 60))

def run(stage, command):
    remaining = 180 - (time.monotonic() - started)
    assert remaining > 0, 'Aggregate native budget exhausted'
    t = time.monotonic()
    try:
        result = subprocess.run(command, cwd=sources, env=env, capture_output=True,
                                timeout=min(60, remaining), preexec_fn=limits)
        code, stdout, stderr = result.returncode, result.stdout, result.stderr
    except subprocess.TimeoutExpired as error:
        code, stdout, stderr = 124, error.stdout or b'', error.stderr or b''
    (evidence/(stage+'.stdout')).write_bytes(stdout)
    (evidence/(stage+'.stderr')).write_bytes(stderr)
    receipt = {'command': command, 'cwd': str(sources), 'returncode': code,
               'elapsed_seconds': time.monotonic()-t,
               'stdout_sha256': sha(stdout), 'stderr_sha256': sha(stderr),
               'limits': {'address_bytes': 2*1024**3, 'stack_bytes': 64*1024**2,
                          'cpu_seconds': 60, 'threads': 1}}
    write_json(evidence/(stage+'.json'), receipt)
    summary['native_processes'] += 1
    write_json(evidence/'summary.json', summary)
    print(stage + ': exit ' + str(code), flush=True)
    if code != 0:
        summary['status'] = 'FAILED'
        summary['failed_stage'] = stage
        write_json(evidence/'summary.json', summary)
        raise SystemExit(code if code > 0 else 1)
    return stdout.decode('utf-8', errors='replace')

for index, target in enumerate(plan['targets']):
    body = (packet/target['source']).read_bytes()
    assert sha(body) == target['sha256']
    source = sources/(target['module'].replace('.', '/')+'.lean')
    obj = objects/(target['module'].replace('.', '/')+'.olean')
    source.parent.mkdir(parents=True, exist_ok=True)
    obj.parent.mkdir(parents=True, exist_ok=True)
    source.write_bytes(body)
    prefix = str(index).zfill(2)
    if 'reuse_compiled' in target:
        reuse = target['reuse_compiled']
        receipt_bytes = (packet/reuse['receipt']).read_bytes()
        assert sha(receipt_bytes) == reuse['receipt_sha256']
        receipt = json.loads(receipt_bytes)
        assert receipt['returncode'] == 0
        assert '-DwarningAsError=true' in receipt['command']
        assert receipt['command'][-1].endswith(target['module'].replace('.', '/')+'.lean')
        (evidence/(prefix+'-compile-original.json')).write_bytes(receipt_bytes)
        for stream in ['stdout', 'stderr']:
            original = (packet/reuse['receipt']).with_suffix('.'+stream).read_bytes()
            assert sha(original) == receipt[stream+'_sha256']
            (evidence/(prefix+'-compile-original.'+stream)).write_bytes(original)
        previous_source = (packet/reuse['source']).read_bytes()
        assert sha(previous_source) == target['sha256']
        compiled = git_blob(reuse['blob'])
        assert sha(compiled) == reuse['sha256']
        obj.write_bytes(compiled)
        write_json(evidence/(prefix+'-compile-reused.json'), reuse)
    else:
        run(prefix+'-compile', [str(args.lean), '-j1', '-s65536', '-DwarningAsError=true',
                               '--root='+str(sources), '-o', str(obj), str(source)])
    object_sha = sha(obj.read_bytes())
    if 'reuse_replay' in target:
        replay = target['reuse_replay']
        raw = (packet/replay['receipt']).read_bytes()
        assert sha(raw) == replay['receipt_sha256']
        previous = json.loads(raw)
        assert previous['returncode'] == 0
        assert previous['command'][-2:] == ['--verbose', target['module']]
        assert previous['command'][0].endswith('/lean4checker')
        out = (packet/replay['stdout']).read_bytes()
        err = (packet/replay['stderr']).read_bytes()
        assert sha(out) == previous['stdout_sha256']
        assert sha(err) == previous['stderr_sha256']
        assert replay['object_sha256'] == object_sha
        (evidence/(prefix+'-replay-original.json')).write_bytes(raw)
        (evidence/(prefix+'-replay-original.stdout')).write_bytes(out)
        (evidence/(prefix+'-replay-original.stderr')).write_bytes(err)
        replay_stdout = out.decode()
        write_json(evidence/(prefix+'-replay-reused.json'), replay)
    else:
        replay_stdout = run(prefix+'-replay', [str(checker_binary), '--verbose', target['module']])
    assert re.findall(r'^replaying (\S+)$', replay_stdout, re.M) == [target['module']]
    assert sha(obj.read_bytes()) == object_sha
    audit = sources/('Audit'+prefix+'.lean')
    names = target['endpoints']
    audit_bytes = (packet/target['audit']).read_bytes()
    assert sha(audit_bytes) == target['audit_sha256']
    audit.write_bytes(audit_bytes)
    audit_stdout = run(prefix+'-audit', [str(args.lean), '-j1', '-s65536',
                                       '-DwarningAsError=true', '--root='+str(sources), str(audit)])
    matches = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", audit_stdout)
    axioms = {name: [x.strip() for x in text.split(',') if x.strip()] for name, text in matches}
    assert set(axioms) == set(names), (set(names)-set(axioms), set(axioms)-set(names))
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    assert all(set(values) <= allowed for values in axioms.values())
    assert all(name in audit_stdout for name in names)
    assert sha(dep_object.read_bytes()) == dependency['object_sha256']
    summary['targets'].append({'module': target['module'], 'source_sha256': target['sha256'],
                              'object_sha256': object_sha, 'axioms': axioms, 'status': 'PASSED'})
    write_json(evidence/'summary.json', summary)
summary['status'] = 'PASSED_TARGET_ONLY'
summary['endpoint_count'] = sum(len(x['axioms']) for x in summary['targets'])
summary['native_seconds'] = time.monotonic()-started
write_json(evidence/'summary.json', summary)
print(json.dumps(summary), flush=True)
