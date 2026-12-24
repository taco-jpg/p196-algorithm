"""Complete missing original-object replay/audit without recompiling its proof."""
import hashlib
import json
import os
import pathlib
import resource
import subprocess
import sys
import time

ROOT = pathlib.Path('/workspace/scratch/4b38b451f007/p196_nonfull_b')
RUNTIME = pathlib.Path('/tmp/p196-direct196-runtime-x05dfni5')
CFG = json.loads((RUNTIME / 'runtime.json').read_text())
RECOVERED = RUNTIME / 'B_obstruction_available'
OVERLAY = ROOT / 'dependency_overlay'
ATTEMPT = sys.argv[1] if len(sys.argv) > 1 else 'attempt2'
OUT = ROOT / f'verification/original_B_missing_replay_{ATTEMPT}'
OUT.mkdir(exist_ok=True)
MODULE = 'P196.Direct196Overflow.BTwoOverflowObstruction'
REL = pathlib.Path(*MODULE.split('.'))
SOURCE = RECOVERED / 'lean' / REL.with_suffix('.lean')
OBJECT = SOURCE.with_suffix('.olean')

def sha(p):
    return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()

assert sha(SOURCE) == '2df008ba9931878515eff1bc419256334c3e5e6760999a2cc3b1f437c758d30a'
assert sha(OBJECT) == 'e422568cbd75bbcf64051ff156d64fe52b3cf796d82ed147eac63bf2075caf92'
assert sha(OVERLAY / REL.with_suffix('.olean')) == sha(OBJECT)
author = json.loads((RECOVERED / 'receipt.json').read_text())
manifest = json.loads((RECOVERED / 'manifest.json').read_text())
modules = {m['module']: m for m in manifest['modules']}
accepted_receipt = json.loads((RUNTIME / 'dependency_identity_receipt.json').read_text())
accepted = {m['module']: m for m in accepted_receipt['coverage']}
assert not accepted_receipt['gaps']
pending = list(modules[MODULE]['imports'])
seen = set()
bindings = []
while pending:
    module = pending.pop()
    if not module.startswith('P196.') or module in seen:
        continue
    seen.add(module)
    old = modules[module]
    ac = accepted[module]
    rel = pathlib.Path(*module.split('.'))
    s = sha(OVERLAY / rel.with_suffix('.lean'))
    o = sha(OVERLAY / rel.with_suffix('.olean'))
    assert s == old['source_sha256'] == ac['source_sha256'], module
    assert o == old['olean_sha256'] == ac['object_sha256'], module
    bindings.append(dict(module=module, source_sha256=s, object_sha256=o,
                         accepted_kernel_key=ac['kernel_key'],
                         accepted_evidence=ac['evidence']))
    pending.extend(old['imports'])

# The official checker resolves each target's realPath while discovering
# module names. Dependencies can remain symlinks; this target needs a real
# file under an actual search root. The copied object is byte-identical.
visible_object = OVERLAY / REL.with_suffix('.olean')
if visible_object.is_symlink():
    temporary = visible_object.with_suffix('.olean.original-copy-tmp')
    temporary.write_bytes(OBJECT.read_bytes())
    assert sha(temporary) == sha(OBJECT)
    os.replace(temporary, visible_object)
assert not visible_object.is_symlink()
assert sha(visible_object) == sha(OBJECT)

env = os.environ.copy()
env['LEAN_SYSROOT'] = CFG['lean_sysroot']
env['LEAN_PATH'] = ':'.join([str(ROOT / 'lean'), str(OVERLAY)])
env['PATH'] = str(pathlib.Path(CFG['lean']).parent) + ':' + env['PATH']
original_audit = OUT / 'OriginalBImportedAudit.lean'
original_audit.write_text('''import P196.Direct196Overflow.BTwoOverflowObstruction
#print axioms Direct196Overflow.BTwoOverflowObstruction.prefix_two_good
#print axioms Direct196Overflow.BTwoOverflowObstruction.good_step
#print axioms Direct196Overflow.BTwoOverflowObstruction.good_no_terminal
''')
adapter_audit = OUT / 'AdapterImportedAudit.lean'
adapter_audit.write_text('''import P196Research13.BNonfullSuffix
#print axioms P196Research13.BNonfullSuffix.good_no_suffix_terminal
''')
receipt = {
    'scope': 'Missing original-object replay and imported endpoint audits only; no original proof compilation',
    'status': 'RUNNING', 'module': MODULE, 'attempt': ATTEMPT,
    'target_discovery_copy': {'path': str(visible_object), 'sha256': sha(visible_object),
                              'regular_file': True, 'original_object_unchanged': True},
    'coordination_issue_comment': 'https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8042505035',
    'original_compilation_attribution': {
        'source_commit': author['source_commit'], 'workflow_run': author['run'],
        'job': author['job'], 'artifact': author['artifact'],
        'artifact_sha256': author['artifact_sha256'],
        'source_sha256': sha(SOURCE), 'object_sha256': sha(OBJECT),
        'original_trace_sha256': sha(SOURCE.with_suffix('.trace')),
        'original_failed_gate_status_preserved': True,
        'original_proof_recompiled': False,
    },
    'dependency_identity_receipt_sha256': sha(RUNTIME / 'dependency_identity_receipt.json'),
    'dependency_closure': sorted(bindings, key=lambda x: x['module']),
    'dependency_closure_count': len(bindings),
    'compiler_sha256': sha(CFG['lean']), 'checker_sha256': sha(CFG['checker']),
    'checker_source_commit': CFG['checker_source_commit'],
    'object_sha256_before': sha(OBJECT), 'source_sha256_before': sha(SOURCE),
    'adapter_source_sha256': sha(ROOT / 'lean/P196Research13/BNonfullSuffix.lean'),
    'adapter_object_sha256': sha(ROOT / 'lean/P196Research13/BNonfullSuffix.olean'),
    'original_audit_source_sha256': sha(original_audit),
    'adapter_audit_source_sha256': sha(adapter_audit),
    'lean_path': env['LEAN_PATH'], 'memory_limit_bytes': 8 * 1024**3,
    'timeout_seconds': 1200, 'steps': [],
}
receipt_path = OUT / 'receipt.json'

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))

def save():
    receipt['source_sha256_after'] = sha(SOURCE)
    receipt['object_sha256_after'] = sha(OBJECT)
    receipt['source_unchanged'] = receipt['source_sha256_before'] == sha(SOURCE)
    receipt['object_unchanged'] = receipt['object_sha256_before'] == sha(OBJECT)
    receipt_path.write_text(json.dumps(receipt, indent=2) + '\n')

def run(label, command):
    path = OUT / f'{label}.log'
    started = time.monotonic()
    usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
    with path.open('w') as log:
        try:
            result = subprocess.run(command, cwd=ROOT / 'lean', env=env,
                                    stdout=log, stderr=subprocess.STDOUT,
                                    timeout=1200, preexec_fn=limits)
            code = result.returncode
        except subprocess.TimeoutExpired:
            code = 'TIMEOUT_1200'
    usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
    entry = dict(label=label, command=command, exit=code,
                 seconds=time.monotonic() - started,
                 log_path=str(path), log_sha256=sha(path),
                 cpu_user_seconds=usage_after.ru_utime-usage_before.ru_utime,
                 cpu_system_seconds=usage_after.ru_stime-usage_before.ru_stime,
                 child_peak_rss_kib_cumulative=usage_after.ru_maxrss)
    receipt['steps'].append(entry)
    save()
    print(json.dumps(entry, indent=2), flush=True)
    print(path.read_text(), flush=True)
    if code != 0:
        receipt['status'] = 'FAILED'
        save()
        raise SystemExit(1)

save()
print(f'Validated exact accepted dependency closure: {len(bindings)} modules.', flush=True)
run('original_three_endpoint_audit', [CFG['lean'], '-j1', '-DwarningAsError=true',
                                    f'--root={OUT}', str(original_audit)])
run('adapter_imported_audit', [CFG['lean'], '-j1', '-DwarningAsError=true',
                             f'--root={OUT}', str(adapter_audit)])
run('original_object_kernel', [CFG['checker'], '--verbose', MODULE])
receipt['status'] = 'PASSED'
save()
assert receipt['source_unchanged'] and receipt['object_unchanged']
print(str(receipt_path), flush=True)
