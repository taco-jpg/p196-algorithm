"""DATA-only custody and import-path preparation; launches no Lean process."""
import ast
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import time

ROOT = Path(__file__).resolve().parent
OVERLAY = Path('/workspace/scratch/uniform-small-phase-audit-overlay-0001')
OBJECTS = OVERLAY / 'objects'
AUDIT = OVERLAY / 'audit'
RUNTIME = Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
FOUNDATION = Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects')
ACCEPTED = Path('/home/agent/uniform_six_native_prep_0001/accepted63_objects')
MODULE = 'UpperTenSmallPhaseSuccessor'

def bind(path):
    path = Path(path)
    body = path.read_bytes()
    return {'bytes': len(body), 'sha256': hashlib.sha256(body).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob '+str(len(body)).encode()+b'\0'+body).hexdigest(),
            'mode': '100644'}

def write_new_or_exact(path, body):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == body, str(path)
    else:
        path.write_bytes(body)

def json_body(value):
    return (json.dumps(value, indent=2, ensure_ascii=False)+'\n').encode()

# Preserve the complete failed sixth attempt without overwriting any prior body.
attempt6 = ROOT / 'history/attempt6'
attempt6_files = [
    'AUDIT_REPAIRED_RESULT.json', 'PRELAUNCH_REPAIRED_AUDIT_LEDGER.json',
    'AUDIT_REPAIRED_STDOUT.jsonl', 'imported_audit_repaired.log',
    'PARENT_REPAIRED_AUDIT_RELEASE.json', 'verify_repaired_audit.py',
    'AUDIT_ELABORATION_CORRECTION.json', 'AUDIT_REPAIRED_MARKER_DIAGNOSTIC.json',
    MODULE+'Audit.lean', MODULE+'AuditRepairedDiagnostic.lean',
]
for name in attempt6_files:
    write_new_or_exact(attempt6/name, (ROOT/name).read_bytes())
assert not (ROOT/'AUDIT_REPAIRED_PROGRESS.txt').exists()
write_new_or_exact(attempt6/'PROGRESS_FILE_OBSERVATION.json', json_body({
    'schema': 1, 'path': str(ROOT/'AUDIT_REPAIRED_PROGRESS.txt'),
    'exists_after_terminal_attempt': False,
    'qualification': 'The attempt did not observably reach its first after-import file marker. No cause is inferred.'
}))

report_paths = [
    'history/attempt1/LEAN_VERIFICATION.json',
    'history/attempt2/LEAN_VERIFICATION.json',
    'history/attempt3/AUDIT_RECOVERY_RESULT.json',
    'history/attempt4/AUDIT_RECOVERY_AFTER_HOLD_RESULT.json',
    'history/attempt5/AUDIT_FILE_DIAGNOSTIC_RESULT.json',
    'history/attempt6/AUDIT_REPAIRED_RESULT.json',
]
reports = [json.loads((ROOT/p).read_text()) for p in report_paths]
stages = [stage for report in reports for stage in report['stages']]
assert len(stages) == 8
assert all(r['status'] == 'FAILED' for r in reports)
base = reports[1]
assert [s['returncode'] for s in base['stages'][:2]] == [0, 0]
assert bind(ROOT/(MODULE+'.lean')) == base['source']
assert bind(ROOT/(MODULE+'.olean')) == base['object']
repair = json.loads((ROOT/'AUDIT_ELABORATION_CORRECTION.json').read_text())
assert bind(ROOT/(MODULE+'Audit.lean')) == repair['current_audit']
status = {
    'schema': 1,
    'status': 'COMPILE_REPLAY_PASS_CURRENT_AUDIT_UNRESOLVED',
    'source': base['source'], 'object': base['object'],
    'current_audit': repair['current_audit'],
    'reports': [{'path': p, 'binding': bind(ROOT/p), 'status': r['status']}
                for p, r in zip(report_paths, reports)],
    'actual_attempts': 6, 'actual_native_processes': 8,
    'actual_cumulative_stage_seconds': sum(s['seconds'] for s in stages),
    'compile_pass': True, 'official_replay_pass': True,
    'full_literal_audit_pass': False,
    'successful_compile_and_replay_repeated': False,
    'actual_active_native_processes_in_this_lane': 0,
    'latest_effective_audit': reports[-1]['audit_effective'],
    'latest_audit_observation': 'Timed out before any durable after-import marker; repair not observably reached.',
    'cause_of_timeouts': 'UNESTABLISHED',
    'accepted_global_pool_change': 0, 'P196': 'UNDECIDED',
    'preparation_qualification': 'Earlier PREPARED status strings remain immutable historical preparation records; these actual reports supersede their execution state.',
}
write_new_or_exact(ROOT/'CURRENT_STATUS.json', json_body(status))

# Recover the literal old search list by parsing the saved driver as DATA.
# This does not import or execute the driver.
driver = ROOT/'verify_repaired_audit.py'
source = driver.read_text()
tree = ast.parse(source)
matches = [n for n in tree.body if isinstance(n, ast.Assign)
           and isinstance(n.targets[0], ast.Subscript)
           and ast.unparse(n.targets[0]) == "env['LEAN_PATH']"]
assert len(matches) == 1
node = matches[0]
assert isinstance(node.value, ast.Call) and ast.unparse(node.value.func) == 'os.pathsep.join'
args = node.value.args
assert len(args) == 1 and isinstance(args[0], ast.List)
elts = args[0].elts
assert len(elts) == 4
assert ast.unparse(elts[0]) == 'str(root)'
assert isinstance(elts[1], ast.Starred)
middle = ast.literal_eval(elts[1].value)
assert all(isinstance(p, str) and p.startswith('/') for p in middle)
assert ast.unparse(elts[2]) == 'str(foundation_root)'
assert ast.unparse(elts[3]) == "str(runtime / 'lean4/lib/lean')"
old_roots = [str(ROOT), *middle, str(FOUNDATION), str(RUNTIME/'lean4/lib/lean')]

inputs = json.loads((ROOT/'INPUT_OBJECT_BINDINGS.json').read_text())
assert len(inputs) == 57
objects = dict(inputs)
objects[str(ROOT/(MODULE+'.olean'))] = base['object']['sha256']
assert len(objects) == 58
OBJECTS.mkdir(parents=True, exist_ok=True)
AUDIT.mkdir(parents=True, exist_ok=True)
rows = []
module_names = set()
old_resolution = []
for original, expected in objects.items():
    src = Path(original)
    relative = src.relative_to(ACCEPTED) if src.is_relative_to(ACCEPTED) else Path(src.name)
    module = '.'.join(relative.with_suffix('').parts)
    assert module not in module_names
    module_names.add(module)
    before = bind(src)
    assert before['sha256'] == expected
    assert src.is_file() and not src.is_symlink()
    candidates = []
    for index, search in enumerate(old_roots):
        candidate = Path(search)/relative
        if candidate.is_file():
            actual = bind(candidate)
            candidates.append({'root_index': index, 'path': str(candidate), 'binding': actual})
    assert candidates and candidates[0]['binding'] == before
    assert all(candidate['binding'] == before for candidate in candidates)
    old_resolution.append({'module': module, 'relative_path': relative.as_posix(),
                           'first_resolution': candidates[0]['path'], 'all_existing_candidates': candidates})
    dst = OBJECTS/relative
    dst.parent.mkdir(parents=True, exist_ok=True)
    src_stat = src.stat()
    if dst.exists():
        assert bind(dst) == before
        method = 'existing_exact_preparation'
    elif src_stat.st_dev == OBJECTS.stat().st_dev:
        os.link(src, dst)
        method = 'same_filesystem_hardlink'
    else:
        shutil.copy2(src, dst)
        method = 'cross_filesystem_exact_copy'
    after = bind(dst)
    assert after == before
    assert stat.S_IMODE(dst.stat().st_mode) == stat.S_IMODE(src_stat.st_mode)
    assert bind(src) == before
    rows.append({'module': module, 'relative_path': relative.as_posix(),
                 'role': 'compiled_current_result' if module == MODULE else 'pinned_input',
                 'original_path': str(src), 'overlay_path': str(dst),
                 'binding': before, 'transfer': method,
                 'original_device': src_stat.st_dev, 'overlay_device': dst.stat().st_dev,
                 'original_inode': src_stat.st_ino, 'overlay_inode': dst.stat().st_ino,
                 'permissions': stat.S_IMODE(dst.stat().st_mode)})

audit_rows = []
for name in [MODULE+'.lean', MODULE+'Audit.lean', MODULE+'AuditRepairedDiagnostic.lean']:
    write_new_or_exact(AUDIT/name, (ROOT/name).read_bytes())
    assert bind(AUDIT/name) == bind(ROOT/name)
    audit_rows.append({'original_path': str(ROOT/name), 'overlay_path': str(AUDIT/name),
                       'binding': bind(AUDIT/name)})
assert not (AUDIT/'AUDIT_REPAIRED_PROGRESS.txt').exists()
assert not list(AUDIT.glob('*.olean'))
assert len(list(OBJECTS.rglob('*.olean'))) == 58
assert len({r['overlay_device'] for r in rows}) == 1
for row in rows:
    assert bind(row['overlay_path']) == row['binding']
    # No project object is shadowed by the unchanged standard-library tree.
    assert not (RUNTIME/'lean4/lib/lean'/row['relative_path']).exists()

runtime = base['runtime']
assert bind(RUNTIME/'lean4/bin/lean') == runtime['compiler']
assert bind(RUNTIME/'checker/.lake/build/bin/lean4checker') == runtime['checker']
diagnostic = json.loads((ROOT/'AUDIT_REPAIRED_MARKER_DIAGNOSTIC.json').read_text())
effective = (AUDIT/diagnostic['effective_path']).read_text()
for marker in diagnostic['markers']:
    assert effective.count(marker) == 1
    effective = effective.replace(marker, '', 1)
assert effective == (AUDIT/(MODULE+'Audit.lean')).read_text()
op = repair['operation']
at = op['offset']
current = (AUDIT/(MODULE+'Audit.lean')).read_text()
assert current[at:at+len(op['after'])] == op['after']
inverse = current[:at]+op['before']+current[at+len(op['after']):]
assert inverse == (ROOT/'history/audit_proof_term_before'/(MODULE+'Audit.lean')).read_text()

receipt = {
    'schema': 1, 'status': 'DATA_ONLY_EXACT_OVERLAY_READY_NO_NATIVE_LAUNCH',
    'prepared_at_unix_ns': time.time_ns(),
    'driver_read_as_data': {'path': str(driver), 'binding': bind(driver),
                            'literal_search_assignment': ast.get_source_segment(source, node)},
    'old_lean_path': old_roots, 'old_search_root_count': len(old_roots),
    'old_module_resolution': old_resolution,
    'overlay': str(OVERLAY), 'project_object_root': str(OBJECTS),
    'planned_cwd': str(AUDIT),
    'planned_lean_path': [str(OBJECTS), str(RUNTIME/'lean4/lib/lean')],
    'planned_path_prefix': str(RUNTIME/'lean4/bin'),
    'planned_ld_library_path': str(RUNTIME/'lean4/lib/lean'),
    'module_path_and_whole_byte_bindings': rows,
    'input_count': 57, 'compiled_result_count': 1,
    'total_object_bytes': sum(r['binding']['bytes'] for r in rows),
    'transfer_counts': {method: sum(r['transfer'] == method for r in rows)
                        for method in sorted({r['transfer'] for r in rows})},
    'exact_audit_and_source_copies': audit_rows,
    'runtime': runtime, 'limits': base['limits'], 'selected_cpu': [8],
    'current_audit_proof_term_correction': bind(ROOT/'AUDIT_ELABORATION_CORRECTION.json'),
    'correction_offset_unit': 'Unicode string characters, as used by Python str slicing',
    'effective_audit_marker_inverse_verified': True,
    'canonical_audit_proof_term_inverse_verified': True,
    'six_example_headers_and_three_axiom_queries_preserved': True,
    'native_processes_launched': 0, 'compile_repeated': False, 'replay_repeated': False,
    'prior_status': {'path': str(ROOT/'CURRENT_STATUS.json'), 'binding': bind(ROOT/'CURRENT_STATUS.json')},
    'prior_native_processes': 8,
    'prior_cumulative_stage_seconds': status['actual_cumulative_stage_seconds'],
    'inference_limit': 'The overlay provides one unambiguous project-object tree on one filesystem. It does not establish the cause of any timeout or predict audit performance. Native audit requires a separately coordinated slot.',
}
write_new_or_exact(OVERLAY/'EXACT_OBJECT_OVERLAY.json', json_body(receipt))
write_new_or_exact(ROOT/'EXACT_OBJECT_OVERLAY.json', json_body(receipt))
print(json.dumps({'status': receipt['status'], 'old_roots': len(old_roots),
                  'objects': len(rows), 'bytes': receipt['total_object_bytes'],
                  'transfers': receipt['transfer_counts'],
                  'receipt': str(OVERLAY/'EXACT_OBJECT_OVERLAY.json'),
                  'receipt_binding': bind(OVERLAY/'EXACT_OBJECT_OVERLAY.json'),
                  'prior_native_processes': 8,
                  'prior_cumulative_seconds': status['actual_cumulative_stage_seconds']}))
