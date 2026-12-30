from pathlib import Path
import datetime, hashlib, json, os, stat, time

SOURCE_ROOT = Path('/workspace/scratch/cap-three-unrun-after-reflected195')
TRANSPORT_ROOT = Path('/workspace/scratch/root516-library-transport198')
DEST = Path('/workspace/scratch/431c7bc01f16/runtime529/ROOT516_RETAINED_CUSTODY.json')

def identify(path):
    p = Path(path)
    if not p.is_file():
        return {'path': str(p), 'exists': False}
    before = p.stat()
    h = hashlib.sha256()
    g = hashlib.sha1(b'blob ' + str(before.st_size).encode() + b'\0')
    with p.open('rb') as f:
        while block := f.read(1024 * 1024):
            h.update(block)
            g.update(block)
    after = p.stat()
    return {'path': str(p), 'resolved_path': str(p.resolve()), 'exists': True,
            'bytes': after.st_size, 'sha256': h.hexdigest(), 'git_blob_sha1': g.hexdigest(),
            'permissions': stat.S_IMODE(after.st_mode), 'symlink': p.is_symlink(),
            'unchanged_during_read': (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns)
            == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns)}

def check(path, binding):
    actual = identify(path)
    keys = [k for k in ('bytes', 'sha256', 'git_blob_sha1') if k in binding]
    actual['expected'] = {k: binding[k] for k in keys}
    actual['binding_match'] = actual.get('exists', False) and actual.get('unchanged_during_read', False) and all(actual[k] == binding[k] for k in keys)
    return actual

started = time.monotonic()
inputs = json.loads((SOURCE_ROOT / 'INPUT_BINDINGS.json').read_text())
runtime = json.loads((SOURCE_ROOT / 'NATIVE_RUNTIME_MAP.json').read_text())
admission = json.loads((SOURCE_ROOT / 'CURRENT_PARENT_ADMISSION_BINDING.json').read_text())
scope = json.loads((SOURCE_ROOT / 'CONTINUATION_SCOPE.json').read_text())
report = {'status': 'READ_ONLY_RETAINED_OBJECT_AND_SOURCE_CUSTODY_CHECK',
          'recorded_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'owner_request': 'Root599 relaying Root516 Serotine16520',
          'transport_root': str(TRANSPORT_ROOT), 'operational_root': str(SOURCE_ROOT),
          'input_bindings': identify(SOURCE_ROOT / 'INPUT_BINDINGS.json'),
          'current_physical_binding': identify(SOURCE_ROOT / 'ROOT_CURRENT_PHYSICAL_BINDING.json'),
          'native_commands_executed': 0, 'controllers_executed': 0, 'provider_replays': 0,
          'original_files_modified': 0, 'private_session_files_read_or_copied': 0,
          'old_fence8_activated': False, 'native_authority_granted': False,
          'objects': [], 'sources_and_audits': [], 'runtime_files': [], 'admission_evidence': []}
for item in inputs['objects']:
    row = check(item['path'], item['binding'])
    row['module'] = item['module']
    row['baseline_path'] = item.get('baseline_path')
    report['objects'].append(row)
for key, item in inputs['sources'].items():
    row = check(item['path'], item['binding'])
    row.update({'key': key, 'module': item['module'], 'role': item['role']})
    report['sources_and_audits'].append(row)
for category in ('original', 'current'):
    for item in runtime[category]:
        row = check(item['path'], item)
        row['category'] = category
        report['runtime_files'].append(row)
for name, entry in admission['actual_report_and_terminal'].items():
    row = check(SOURCE_ROOT / entry['file'], entry['binding'])
    row['role'] = name
    report['admission_evidence'].append(row)
for name in ('root_admission', 'native_library_readback'):
    entry = admission[name]
    row = check(SOURCE_ROOT / entry['file'], entry['binding'])
    row['role'] = name
    report['admission_evidence'].append(row)
report['admission_status_recorded'] = admission['status']
report['admitted_parent_module_recorded'] = admission['module']
report['historical_input_status_retained'] = inputs['status']
report['historical_input_confirmed_count'] = inputs['currently_confirmed_accepted_inputs']
report['required_input_count'] = inputs['required_accepted_inputs_before_activation']
report['selected_modules'] = scope['selected_modules']
report['current_scope_status_recorded'] = scope['status']
report['source_origin_and_review_bindings'] = [{k: c[k] for k in ('module', 'source_origin', 'source_readback', 'source_binding', 'audit_binding', 'imports', 'peer')} for c in inputs['components']]
report['prior_execution_qualification'] = scope['scope_of_unrun']
report['old70705_status'] = scope['old70705_status']
report['old70705_remainder_may_be_discarded'] = scope['old70705_remainder_may_be_discarded']
standard_missing = []
standard_size_mismatch = []
for item in inputs['runtime_and_standard']:
    p = Path(item['path'])
    if not p.is_file():
        standard_missing.append(item['path'])
    elif p.stat().st_size != item['bytes']:
        standard_size_mismatch.append(item['path'])
report['bound_runtime_and_standard_metadata'] = {'rows': len(inputs['runtime_and_standard']), 'missing_paths': standard_missing, 'size_mismatches': standard_size_mismatch, 'bulk_content_rehash_performed': False}
report['selected_module_object_paths'] = [{'module': m, 'path': str(SOURCE_ROOT / 'objects' / (m + '.olean')), 'exists': (SOURCE_ROOT / 'objects' / (m + '.olean')).is_file(), 'absence_does_not_resolve_unknown_old70705_remainder': True} for m in scope['selected_modules']]
report['summary'] = {'objects': len(report['objects']), 'object_bytes': sum(x.get('bytes', 0) for x in report['objects']), 'objects_exact': sum(x['binding_match'] for x in report['objects']), 'source_and_audit_files': len(report['sources_and_audits']), 'sources_and_audits_exact': sum(x['binding_match'] for x in report['sources_and_audits']), 'runtime_files_exact': sum(x['binding_match'] for x in report['runtime_files']), 'runtime_files_missing': sum(not x.get('exists') for x in report['runtime_files']), 'admission_evidence_files_exact': sum(x['binding_match'] for x in report['admission_evidence']), 'wall_seconds': time.monotonic() - started}
report['qualification'] = 'This is a physical-custody manifest only, not new Lean verification, new admission, or execution authorization. Existing parent admission and interrupted-history qualifications are preserved. No old controller was run.'
DEST.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'output': str(DEST), 'sha256': hashlib.sha256(DEST.read_bytes()).hexdigest(), 'summary': report['summary'], 'runtime_metadata': {'rows': len(inputs['runtime_and_standard']), 'missing_count': len(standard_missing), 'missing_sample': standard_missing[:5], 'size_mismatch_count': len(standard_size_mismatch)}, 'selected_modules': report['selected_modules']}))
