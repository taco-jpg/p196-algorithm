from pathlib import Path
import ast, hashlib, json, os, shutil, time

root = Path(__file__).resolve().parent
work = Path('/workspace/scratch/uniform-lower-return-interior-run-0001')
module = 'UpperTenLowerReturnInterior'
overlay_path = Path('/workspace/scratch/uniform-small-phase-audit-overlay-0001/EXACT_OBJECT_OVERLAY.json')

def binding(path):
    p = Path(path)
    size = p.stat().st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
    with p.open('rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''):
            sha.update(block)
            git.update(block)
    return {'bytes': size, 'sha256': sha.hexdigest(), 'git_blob_sha1': git.hexdigest(), 'mode': '100644'}

def save(name, value):
    (root / name).write_text(json.dumps(value, indent=2) + '\n')

assert not (root / 'FIRST_RUN_PREPARATION.json').exists()
assert not work.exists() or (root / 'PREPARATION_PERMISSION_SELECTOR_FAILURE.json').exists()
old = (root / 'verify_three_stages.py').read_text()
bindings = json.loads((root / 'INPUT_OBJECT_BINDINGS.json').read_text())
overlay = json.loads(overlay_path.read_text())
rows = overlay['module_path_and_whole_byte_bindings']
assert len(rows) == len(bindings) == 58
assert {r['original_path']: r['binding']['sha256'] for r in rows} == bindings
assert binding(root / (module + '.lean'))['sha256'] == 'd2881fa32b575b147bd400ceb99ae85e61cb23409f43c1000d41853c9e158fc9'
assert binding(root / (module + 'Audit.lean'))['sha256'] == 'cba10314ffbc6cad18edbeea2bed3a4ee3071bfc16db8dc458255b7fb8ce2a49'
parent = Path('/home/agent/uniform-upper-ten-small-phase-successor-0001')
assert json.loads((parent / 'LEAN_VERIFICATION.json').read_text())['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
work.mkdir(parents=True, exist_ok=True)
actual_rows = []
for row in rows:
    origin, prior = Path(row['original_path']), Path(row['overlay_path'])
    assert binding(origin) == binding(prior) == row['binding']
    dest = work / row['relative_path']
    dest.parent.mkdir(parents=True, exist_ok=True)
    if not dest.exists():
        os.link(prior, dest)
    assert binding(dest) == row['binding']
    assert dest.stat().st_mode & 0o777 == origin.stat().st_mode & 0o777 == row['permissions']
    actual_rows.append({'module': row['module'], 'relative_path': row['relative_path'], 'original_path': str(origin), 'prior_exact_overlay_path': str(prior), 'current_path': str(dest), 'binding': row['binding'], 'transfer': 'same_filesystem_hardlink', 'permissions': row['permissions']})
source_rows = []
for name in (module + '.lean', module + 'Audit.lean'):
    shutil.copyfile(root / name, work / name)
    os.chmod(work / name, 0o644)
    assert binding(root / name) == binding(work / name)
    source_rows.append({'path': name, 'original_path': str(root / name), 'current_path': str(work / name), 'binding': binding(work / name)})

operations = []
current = old
def replace(before, after):
    global current
    assert current.count(before) == 1, before[:100]
    operations.append({'before': before, 'after': after})
    current = current.replace(before, after, 1)

before = "def binding(p):\n    b = pathlib.Path(p).read_bytes()\n    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(), 'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\\0'+b).hexdigest(), 'mode': '100644'}"
after = "def binding(p):\n    p = pathlib.Path(p); size = p.stat().st_size\n    sha = hashlib.sha256(); git = hashlib.sha1(b'blob '+str(size).encode()+b'\\0')\n    with p.open('rb') as f:\n        for block in iter(lambda: f.read(1024*1024), b''):\n            sha.update(block); git.update(block)\n    return {'bytes': size, 'sha256': sha.hexdigest(), 'git_blob_sha1': git.hexdigest(), 'mode': '100644'}"
replace(before, after)
replace("obj = root / (module+'.olean')", "work = pathlib.Path('/workspace/scratch/uniform-lower-return-interior-run-0001')\npreparation = json.loads((root/'FIRST_RUN_PREPARATION.json').read_text())\nfor r in preparation['module_bindings']:\n    assert binding(r['original_path']) == binding(r['current_path']) == r['binding']\nfor r in preparation['source_and_audit_copies']:\n    assert binding(r['original_path']) == binding(r['current_path']) == r['binding']\nobj = work / (module+'.olean')")
line = next(x for x in current.splitlines() if x.startswith("env['LEAN_PATH'] ="))
replace(line, "env['LEAN_PATH'] = os.pathsep.join([str(work), str(runtime/'lean4/lib/lean')])")
replace("assert not obj.exists() and not (root/'LEAN_VERIFICATION.json').exists()", "assert not obj.exists() and not (root/(module+'.olean')).exists() and not (root/'LEAN_VERIFICATION.json').exists()\nrelease_path = root/'ROOT_FIRST_RUN_AUTHORIZATION.json'\nrelease = json.loads(release_path.read_text())\nassert release['native_attempts_authorized'] == 1 and release['consumed'] is False\nassert release['source_sha256'] == binding(root/(module+'.lean'))['sha256']\nassert release['audit_sha256'] == binding(root/(module+'Audit.lean'))['sha256']\nrelease['consumed'] = True\nrelease['consumed_at_unix_ns'] = time.time_ns()\nrelease_path.write_text(json.dumps(release,indent=2)+'\\n')")
replace("def save():\n    (root/'LEAN_VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\\n')", "report['execution_workdir'] = str(work)\nreport['environment'] = {k:env[k] for k in ['LEAN_PATH','PATH','LD_LIBRARY_PATH']}\nreport['first_run_preparation'] = binding(root/'FIRST_RUN_PREPARATION.json')\nreport['prior_same_component_native_attempts'] = 0\nreport['parent_native_history_is_separate'] = True\nreport['native_processes_started'] = 0\ndef save():\n    (root/'LEAN_VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\\n')\nsave()")
replace("process = subprocess.Popen(command,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup)", "process = subprocess.Popen(command,cwd=work,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup)\n        report['native_processes_started'] += 1\n        save()")
replace("'cwd':str(root)", "'cwd':str(work)")
replace("assert row['dependency_objects_unchanged']", "assert row['dependency_objects_unchanged']\n    row['exact_overlay_objects_unchanged'] = all(binding(r['current_path']) == r['binding'] for r in preparation['module_bindings'])\n    row['exact_execution_source_audit_unchanged'] = all(binding(r['current_path']) == r['binding'] for r in preparation['source_and_audit_copies'])\n    assert row['exact_overlay_objects_unchanged'] and row['exact_execution_source_audit_unchanged']")
replace("print(json.dumps({'status':report['status'],'stages':len(report['stages']),'P196':'UNDECIDED'}),flush=True)", "if obj.exists():\n    import shutil\n    shutil.copyfile(obj,root/(module+'.olean'))\n    assert binding(obj) == binding(root/(module+'.olean'))\n    report['saved_object_copy'] = {'execution_path':str(obj),'saved_path':str(root/(module+'.olean')),'binding':binding(obj),'whole_equal':True}\nreport['cumulative_native_stage_seconds'] = sum(s['seconds'] for s in report['stages'])\nsave()\nprint(json.dumps({'status':report['status'],'stages':len(report['stages']),'P196':'UNDECIDED'}),flush=True)")
ast.parse(current)
recovered = current
for op in reversed(operations):
    assert recovered.count(op['after']) == 1
    recovered = recovered.replace(op['after'], op['before'], 1)
assert recovered == old
(root / 'verify_three_stages_streaming.py').write_text(current)
save('FIRST_RUN_PREPARATION.json', {'schema': 1, 'status': 'DATA_ONLY_PREPARED_NO_NATIVE', 'prepared_at_unix_ns': time.time_ns(), 'workdir': str(work), 'input_count': len(actual_rows), 'module_bindings': actual_rows, 'source_and_audit_copies': source_rows, 'prior_exact_overlay': {'path': str(overlay_path), 'binding': binding(overlay_path)}, 'streaming_chunk_bytes': 1048576, 'single_project_search_root': str(work), 'current_native_processes': 0, 'parent_source_compile_replay_and_audit_repeated': False, 'parent_completed_receipt': binding(parent / 'LEAN_VERIFICATION.json'), 'parent_cumulative_cost_seconds': 403.47885593100364, 'parent_publication': {'commit': '6745b74b956af018c0d057c7a1778c3c6c27129c', 'readback_complete': False}, 'inference_limit': 'Exact restoration and path selection do not establish the cause of any historical timeout.'})
save('STREAMING_RUNNER_DELTA.json', {'schema': 1, 'before': binding(root / 'verify_three_stages.py'), 'after': binding(root / 'verify_three_stages_streaming.py'), 'operations': operations, 'whole_inverse_pass': True, 'source_audit_unchanged': True, 'native_limits_unchanged': True, 'no_native_execution': True})
save('ROOT_FIRST_RUN_AUTHORIZATION.json', {'schema': 1, 'source': 'Parent Root message to uniform_gluing in this session', 'task_id': 'p196-f86-upperten-terminal-lower-full51', 'agent_number': 468, 'fence': 1, 'expires_at_as_reported': 1798451745627, 'source_scope_event': 13472, 'native_attempts_authorized': 1, 'source_sha256': binding(root / (module + '.lean'))['sha256'], 'audit_sha256': binding(root / (module + 'Audit.lean'))['sha256'], 'limits': {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864}, 'consumed': False, 'not_an_independently_queried_live_lease': True})
print(json.dumps({'status': 'PREPARED_ONLY', 'objects': len(actual_rows), 'source': binding(root / (module + '.lean')), 'audit': binding(root / (module + 'Audit.lean')), 'runner': binding(root / 'verify_three_stages_streaming.py'), 'inverse_groups': len(operations), 'native_processes': 0}))
