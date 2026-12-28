"""One separately authorized audit-only run with exact single-tree project imports.

No compilation or official replay is invoked. The release file must be supplied
after Root coordinates this specific attempt; earlier releases cannot authorize it.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import threading
import time

ROOT = Path(__file__).resolve().parent
OVERLAY = Path('/workspace/scratch/uniform-small-phase-audit-overlay-0001')
AUDIT = OVERLAY/'audit'
RUNTIME = Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
MODULE = 'UpperTenSmallPhaseSuccessor'
RESULT = ROOT/'AUDIT_OVERLAY_STREAMING_RESULT.json'
PRELAUNCH = ROOT/'PRELAUNCH_AUDIT_OVERLAY_STREAMING_LEDGER.json'
LOG = ROOT/'imported_audit_overlay_streaming.log'
SAMPLES = ROOT/'AUDIT_OVERLAY_STREAMING_PROCESS_SAMPLES.jsonl'
RELEASE = ROOT/'PARENT_OVERLAY_STREAMING_AUDIT_RELEASE.json'

def binding(path):
    path = Path(path)
    size = path.stat().st_size
    sha256 = hashlib.sha256()
    git_sha1 = hashlib.sha1(b'blob '+str(size).encode()+b'\0')
    read_bytes = 0
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1048576), b''):
            read_bytes += len(chunk)
            sha256.update(chunk)
            git_sha1.update(chunk)
    assert read_bytes == size
    return {'bytes': size, 'sha256': sha256.hexdigest(),
            'git_blob_sha1': git_sha1.hexdigest(), 'mode': '100644'}

def stamp():
    return {'unix_ns': time.time_ns(), 'monotonic_ns': time.monotonic_ns()}

def save(path, value):
    Path(path).write_text(json.dumps(value, indent=2)+'\n')

assert RELEASE.is_file(), 'This exact overlay attempt has no coordinated native release.'
release = json.loads(RELEASE.read_text())
assert release['status'] == 'RELEASED_FOR_ONE_OVERLAY_STREAMING_AUDIT_ONLY'
assert release['attempt'] == 8
assert release['compile_or_replay_authorized'] is False
for path in [RESULT, PRELAUNCH, LOG, SAMPLES]:
    assert not path.exists(), str(path)

overlay = json.loads((ROOT/'EXACT_OBJECT_OVERLAY.json').read_text())
assert binding(ROOT/'EXACT_OBJECT_OVERLAY.json') == binding(OVERLAY/'EXACT_OBJECT_OVERLAY.json')
assert release['overlay_receipt'] == binding(ROOT/'EXACT_OBJECT_OVERLAY.json')
assert overlay['status'] == 'DATA_ONLY_EXACT_OVERLAY_READY_NO_NATIVE_LAUNCH'
assert overlay['input_count'] == 57 and overlay['compiled_result_count'] == 1
assert len(overlay['module_path_and_whole_byte_bindings']) == 58
assert len({r['module'] for r in overlay['module_path_and_whole_byte_bindings']}) == 58
for row in overlay['module_path_and_whole_byte_bindings']:
    assert binding(row['original_path']) == row['binding']
    assert binding(row['overlay_path']) == row['binding']
for row in overlay['exact_audit_and_source_copies']:
    assert binding(row['original_path']) == row['binding']
    assert binding(row['overlay_path']) == row['binding']

base_path = ROOT/'history/attempt2/LEAN_VERIFICATION.json'
base = json.loads(base_path.read_text())
assert base['status'] == 'FAILED' and len(base['stages']) == 3
assert all(s['returncode'] == 0 and not s['timed_out'] for s in base['stages'][:2])
assert base['stages'][2]['timed_out']
obj = ROOT/(MODULE+'.olean')
assert binding(obj) == base['object']
assert binding(ROOT/(MODULE+'.lean')) == base['source']

repair = json.loads((ROOT/'AUDIT_ELABORATION_CORRECTION.json').read_text())
current = (AUDIT/(MODULE+'Audit.lean')).read_text()
assert binding(AUDIT/(MODULE+'Audit.lean')) == repair['current_audit']
op = repair['operation']
offset = op['offset']
assert current[offset:offset+len(op['after'])] == op['after']
inverse = current[:offset]+op['before']+current[offset+len(op['after']):]
assert inverse == (ROOT/'history/audit_proof_term_before'/(MODULE+'Audit.lean')).read_text()
diagnostic = json.loads((ROOT/'AUDIT_REPAIRED_MARKER_DIAGNOSTIC.json').read_text())
assert binding(AUDIT/diagnostic['effective_path']) == diagnostic['effective']
stripped = (AUDIT/diagnostic['effective_path']).read_text()
for marker in diagnostic['markers']:
    assert stripped.count(marker) == 1
    stripped = stripped.replace(marker, '', 1)
assert stripped == current
progress = AUDIT/diagnostic['progress_file']
assert not progress.exists()

status = json.loads((ROOT/'CURRENT_STATUS.json').read_text())
assert status['actual_native_processes'] == 8
assert status['full_literal_audit_pass'] is False
lean = RUNTIME/'lean4/bin/lean'
checker = RUNTIME/'checker/.lake/build/bin/lean4checker'
assert binding(lean) == base['runtime']['compiler']
assert binding(checker) == base['runtime']['checker']
limits = base['limits']
assert limits == {'memory_bytes': 8589934592, 'cpu_seconds': 60,
                  'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864}
assert 8 in os.sched_getaffinity(0)
flags = ['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
command = [str(lean), *flags, diagnostic['effective_path']]
env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join(overlay['planned_lean_path'])
env['PATH'] = overlay['planned_path_prefix']+os.pathsep+env.get('PATH','')
env['LD_LIBRARY_PATH'] = overlay['planned_ld_library_path']

def setup():
    os.setsid()
    os.sched_setaffinity(0, {8})
    resource.setrlimit(resource.RLIMIT_AS, (8589934592,8589934592))
    resource.setrlimit(resource.RLIMIT_CPU, (60,60))
    resource.setrlimit(resource.RLIMIT_STACK, (67108864,67108864))

pre = {
    'schema': 1, 'phase': 'PRELAUNCH_EXACT_OVERLAY_AUDIT_ONLY', 'timestamp': stamp(),
    'attempt': 8, 'source': base['source'], 'object': base['object'],
    'audit_original': base['audit'], 'audit_current': repair['current_audit'],
    'audit_effective': diagnostic['effective'],
    'runtime': base['runtime'], 'limits': limits, 'selected_cpu': [8],
    'command': command, 'cwd': str(AUDIT),
    'environment_bindings': {k: env[k] for k in ['LEAN_PATH','LD_LIBRARY_PATH']},
    'path_prefix': overlay['planned_path_prefix'],
    'overlay_receipt': binding(ROOT/'EXACT_OBJECT_OVERLAY.json'),
    'baseline_report': binding(base_path), 'reused_stage_indices': [0,1],
    'current_status': binding(ROOT/'CURRENT_STATUS.json'),
    'prior_native_processes': 8,
    'prior_cumulative_stage_seconds': status['actual_cumulative_stage_seconds'],
    'compile_or_replay_repeated': False, 'source_or_object_changes': 0,
    'canonical_audit_change_since_attempt6': False,
    'effective_audit_change_since_attempt6': False,
    'cause_of_prior_timeouts': 'UNESTABLISHED',
    'release': release, 'runner': binding(__file__),
    'prior_dispatcher_failure': binding(ROOT/'OVERLAY_PRELAUNCH_FAILURE.json'),
    'post_dispatcher_bindings': binding(ROOT/'OVERLAY_POST_DISPATCHER_BINDINGS.json'),
    'streaming_hash_preparation': binding(ROOT/'OVERLAY_STREAMING_HASH_PREPARATION.json'),
}
save(PRELAUNCH, pre)

# Sampling only reads this child's proc files and its fresh marker file.
stop = threading.Event()
sample_errors = []
def sample_child(pid, start):
    with SAMPLES.open('x') as stream:
        while not stop.is_set():
            row = {'timestamp': stamp(), 'seconds_since_stage_start': time.monotonic()-start,
                   'progress': progress.read_text() if progress.exists() else None}
            for name in ['status','stat','io']:
                try:
                    row[name] = Path(f'/proc/{pid}/{name}').read_text()
                except (FileNotFoundError, ProcessLookupError, PermissionError) as error:
                    row[name] = None
                    row[name+'_observation'] = type(error).__name__
            stream.write(json.dumps(row)+'\n')
            stream.flush()
            stop.wait(0.25)

timing = {'stage_start': stamp(), 'timeout_observed': None,
          'timeout_cleanup_start': None, 'timeout_cleanup_end': None}
started = time.monotonic()
usage_before = resource.getrusage(resource.RUSAGE_CHILDREN)
timed_out = False
with LOG.open('xb') as log:
    timing['launch_start'] = stamp()
    process = subprocess.Popen(command, cwd=AUDIT, env=env, stdout=log,
                               stderr=subprocess.STDOUT, preexec_fn=setup)
    timing['launch_return'] = stamp()
    affinity = sorted(os.sched_getaffinity(process.pid))
    assert affinity == [8]
    sampler = threading.Thread(target=sample_child, args=(process.pid, started), daemon=True)
    sampler.start()
    timing['wait_start'] = stamp()
    try:
        code = process.wait(timeout=60)
        timing['wait_return'] = stamp()
    except subprocess.TimeoutExpired:
        timed_out = True
        timing['timeout_observed'] = stamp()
        timing['wait_return'] = timing['timeout_observed']
        timing['timeout_cleanup_start'] = stamp()
        os.killpg(process.pid, signal.SIGKILL)
        code = process.wait()
        timing['timeout_cleanup_end'] = stamp()
usage_after = resource.getrusage(resource.RUSAGE_CHILDREN)
timing['stage_end'] = stamp()
elapsed = time.monotonic()-started
stop.set()
sampler.join(timeout=2)
assert not sampler.is_alive()
row = {
    'stage': 'imported_audit', 'command': command, 'cwd': str(AUDIT),
    'actual_cpu_affinity': affinity, 'returncode': code, 'timed_out': timed_out,
    'seconds': elapsed, 'timing': timing,
    'child_cpu': {'user_seconds_delta': usage_after.ru_utime-usage_before.ru_utime,
                  'system_seconds_delta': usage_after.ru_stime-usage_before.ru_stime,
                  'measurement': 'RUSAGE_CHILDREN delta; only this one native child was launched.'},
    'elapsed_scope': 'launch, wait, timeout cleanup; post-run hashes and sampler join excluded',
    'log': LOG.name, 'log_sha256': binding(LOG)['sha256'],
    'progress_final': progress.read_text() if progress.exists() else None,
    'progress_samples': {'path': str(SAMPLES), 'binding': binding(SAMPLES)},
}
report = {
    'schema': 1, 'status': 'FAILED' if code != 0 or timed_out else 'AUDIT_EXIT_ZERO_PENDING_LOG_VALIDATION',
    'source': base['source'], 'object': base['object'],
    'audit': repair['current_audit'], 'audit_original': base['audit'],
    'audit_effective': diagnostic['effective'], 'audit_effective_path': str(AUDIT/diagnostic['effective_path']),
    'runtime': base['runtime'], 'foundation': base['foundation'], 'limits': limits,
    'stages': [row], 'overlay_receipt': binding(ROOT/'EXACT_OBJECT_OVERLAY.json'),
    'reused_report_path': 'history/attempt2/LEAN_VERIFICATION.json',
    'reused_report_binding': binding(base_path), 'reused_passed_stage_indices': [0,1],
    'compile_or_replay_repeated': False, 'cause_of_previous_timeout': 'UNESTABLISHED',
    'full_project_endpoint_compiled': False, 'accepted_global_pool_change': 0, 'P196': 'UNDECIDED',
}
save(RESULT, report)
assert binding(ROOT/(MODULE+'.lean')) == base['source']
assert binding(obj) == base['object']
assert binding(ROOT/(MODULE+'Audit.lean')) == repair['current_audit']
for item in overlay['module_path_and_whole_byte_bindings']:
    assert binding(item['original_path']) == item['binding']
    assert binding(item['overlay_path']) == item['binding']
for item in overlay['exact_audit_and_source_copies']:
    assert binding(item['original_path']) == item['binding']
    assert binding(item['overlay_path']) == item['binding']
assert binding(lean) == base['runtime']['compiler']
assert binding(checker) == base['runtime']['checker']
row['all_input_object_source_audit_and_runtime_bindings_unchanged'] = True
if code == 0 and not timed_out:
    text = LOG.read_text()
    blocks = list(re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text))
    queries = re.findall(r'^#print axioms (\w+)$', current, re.MULTILINE)
    assert len(blocks) == len(queries) == 3 and 'sorryAx' not in text
    assert [m.group(1) for m in blocks] == ['P196.Research.'+MODULE+'.'+q for q in queries]
    cursor = 0
    for block in blocks:
        assert not text[cursor:block.start()].strip()
        cursor = block.end()
    assert not text[cursor:].strip()
    groups = [m.group(2) for m in blocks]
    axioms = sorted({a.strip() for group in groups for a in group.split(',') if a.strip()})
    assert set(axioms) <= {'propext','Classical.choice','Quot.sound'}
    assert row['progress_final'] == 'complete'
    report['axioms'] = axioms
    report['status'] = 'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
save(RESULT, report)
print(json.dumps({'status': report['status'], 'stage': row,
                  'prior_native_processes': 8, 'current_native_processes': 1,
                  'cumulative_stage_seconds': status['actual_cumulative_stage_seconds']+elapsed}), flush=True)
