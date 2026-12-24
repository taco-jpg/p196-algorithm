#!/usr/bin/env python3
"""Freeze only actual recovery-v2 source bytes; no imports or native execution."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import shutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CONTROL = HERE / 'controls'
BASE = ROOT / 'recovery/original734'

def record(path):
    b = path.read_bytes()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')

def function_text(path, name):
    text = path.read_text()
    tree = ast.parse(text)
    fn = next(n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name == name)
    return '\n'.join(text.splitlines()[fn.lineno-1:fn.end_lineno])

old = json.loads((ROOT / 'recovery/original_controls_manifest.json').read_text())
plan = json.loads((CONTROL / 'plan.json').read_text())
assert record(CONTROL / 'plan.json')['sha256'] == '3b3e67a4cb5472df3021005e833215c7534a78cf71958cd6b8f56f85bee16b79'
assert len(plan['targets']) == 3 and plan['endpoint_count'] == 836
files = {p.relative_to(CONTROL).as_posix(): record(p) for p in sorted(CONTROL.rglob('*'))
         if p.is_file() and p.name != 'controls_manifest.json'}
assert len(files) == 19 and not any(n.endswith(('.olean', '.ilean', '.trace')) for n in files)
for path in CONTROL.glob('*.py'):
    ast.parse(path.read_text(), filename=str(path))
exact = [n for n in files if n in old['files'] and files[n] == old['files'][n]]
assert len(exact) == 12
for n in [n for n in files if n.startswith(('sources/', 'audits/'))]:
    assert n in exact
for n in ['audit_inventory.json', 'endpoint_names.json', 'original_declarations.json',
          'restoration_plan.json', 'restore_eight.py', 'restore_runtime_materialize.py']:
    assert n in exact
names = json.loads((CONTROL / 'endpoint_names.json').read_text())
all_names = []
for target in plan['targets']:
    module = target['module']
    ordered = names[module]
    assert len(ordered) == len(set(ordered)) == target['endpoint_count']
    expected_audit = 'import ' + module + '\n' + ''.join(
        '#check ' + n + '\n#print axioms ' + n + '\n' for n in ordered)
    assert (CONTROL / target['audit_path']).read_text() == expected_audit
    assert files[target['source_path']]['sha256'] == target['source_sha256']
    all_names += ordered
assert len(all_names) == len(set(all_names)) == 836
accepted = json.loads((CONTROL / 'accepted_imports107.json').read_text())
base = json.loads((BASE / 'plan.json').read_text())
restore = json.loads((CONTROL / 'restoration_plan.json').read_text())
expected = dict(base['input']['accepted_imports'])
for row in restore['additional_accepted_pairs']:
    assert row['module'] not in expected
    expected[row['module']] = {'source_sha256': row['source']['sha256'], 'object_sha256': row['object']['sha256']}
assert accepted == expected and len(accepted) == 107
assert plan['input'] == base['input'] and plan['runtime'] == base['runtime'] and plan['limits'] == base['limits']
assert plan['original_packet_target'] == base['target']
assert [t['accepted_import_count'] for t in plan['targets']] == [9,31,39]
assert [t['complete_closure_count'] for t in plan['targets']] == [9,31,41]
unchanged_controller = ['sha', 'write_json', 'regular', 'parse_checks', 'native_env', 'run_process']
for name in unchanged_controller:
    assert function_text(BASE / 'check_trace_hosted.py', name) == function_text(CONTROL / 'check_three.py', name)
unchanged_wrapper = ['sha', 'save', 'safe_name', 'NoRedirect', 'open_url', 'get_json', 'download', 'restore_runtime']
for name in unchanged_wrapper:
    assert function_text(BASE / 'restore_inputs.py', name) == function_text(CONTROL / 'restore_inputs.py', name)
assert 'normalize_known_restorer_json' not in (CONTROL / 'restore_inputs.py').read_text()
assert 'PENDING_' not in (CONTROL / 'restore_inputs.py').read_text()
assert "LEAN_ROOT / 'audits'" in (CONTROL / 'check_three.py').read_text()
manifest = {
    'schema': 'p196-r21-fixed-existing836-recovery-v2-controls',
    'status': 'PREPARATION_ONLY_UNLAUNCHED_NO_NEW_PROOF_ACCEPTANCE',
    'control_repository_prefix': old['control_repository_prefix'],
    'workflow_repository_path': old['workflow_repository_path'],
    'target_modules': plan['target_order'], 'endpoint_count': 836, 'protected_import_count':107,
    'source_checkpoint': old['source_checkpoint'], 'files': files,
    'recovery': {'old_manifest_sha256':'aa7393b654102a346ba5d889aa9e4109902e0a95cedf416430165d2a50475791',
        'old_missing_control_bodies_not_claimed_recovered': True,
        'exact_old_control_files': exact, 'new_control_revision_requires_fresh_review': True},
}
save(CONTROL / 'controls_manifest.json', manifest)
diffs = HERE / 'diffs'
diffs.mkdir(exist_ok=True)
for before, after in [('check_trace_hosted.py','check_three.py'), ('restore_inputs.py','restore_inputs.py'),
                      ('launch_exact.py','launch_exact.py'), ('collect_results.py','collect_results.py'),
                      ('workflow.yml','workflow.yml')]:
    (diffs / (after + '.patch')).write_text(''.join(difflib.unified_diff(
        (BASE / before).read_text().splitlines(keepends=True),
        (CONTROL / after).read_text().splitlines(keepends=True),
        fromfile='published734/' + before, tofile='recovery836v2/' + after)))
history = HERE / 'history'
history.mkdir(exist_ok=True)
shutil.copyfile(ROOT / 'recovery/original_controls_manifest.json', history / 'original836_controls_manifest.json')
shutil.copyfile(ROOT / 'hosted_preparation/independent_review/recovery_record.json', history / 'prior_review_recovery_record.json')
save(HERE / 'STATIC_CHECK.json', {
    'schema': 'p196-fixed836-recovery-v2-static-check',
    'status': 'SOURCE_AND_METADATA_CHECKED_NO_NATIVE_EXECUTION',
    'controls_manifest': record(CONTROL / 'controls_manifest.json'),
    'actual_control_files_including_manifest': 20, 'old_exact_files': exact,
    'all_three_original_sources_unchanged': True, 'all_original836_audit_directives_unchanged': True,
    'ordered_checks': 836, 'ordered_axiom_records': 836, 'duplicate_endpoint_names': 0,
    'protected_pairs':107, 'same_original99_plus_exact_eight': True,
    'accepted_closure_counts':[9,31,39], 'global_new_prerequisites':plan['targets'][2]['new_prerequisites'],
    'new_stage_count':9, 'source_import_closure_verified_at_runtime':True,
    'original_runtime_fields_and_limits_unchanged': True,
    'unchanged_controller_functions': unchanged_controller,
    'unchanged_wrapper_functions': unchanged_wrapper,
    'old_helper_preserved_byte_exact':'05c1bb7b594fea65e35f03246c7bb1d19a9ea57bad9a0808ef2c3d354c4006ac',
    'normalization_workaround_absent':True,
    'native_invocations':0, 'controller_or_wrapper_executed':False,
    'runtime_or_import_archive_downloads':0, 'branch_or_workflow_activation':False,
    'new_mathematical_acceptance':False, 'independent_review':'PENDING_CURRENT_RECOVERY_REVISION',
})
print(json.dumps({'manifest':record(CONTROL/'controls_manifest.json'),
                  'static':record(HERE/'STATIC_CHECK.json'),
                  'exact_recovered_old_files':len(exact),
                  'total_control_bytes_including_manifest':sum(x['bytes'] for x in files.values())+(CONTROL/'controls_manifest.json').stat().st_size}))
