#!/usr/bin/env python3
"""Recover exact historical accepted imports without compilation or replay."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import shutil
import sys
import tempfile
import zipfile

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/755d05633518')
OUT = ROOT / 'evidence/actual_dependency_reuse'
GATE6 = Path('/tmp/p196_serotine8_accepted_gate6')
CACHE = GATE6 / 'nongrowth-import-closure'
OLD = Path('/workspace/scratch/e2a3b61ec171/p196-followup/docs/audit/active_full_92af_verification.json')
TOOLCHAIN = 'leanprover/lean4:v4.19.0'
OLD_MANIFEST = 'd49a12279bd608513d0109d110529152a782839314e998893b8e96455a09e4a9'
OLD_MISSING = '9bc1d952893ade6e48816d9849c9f37b41f4e27ebdf841c8251d0bde0d0e34dc'
ARTIFACT_SHA = 'af2d940545d87d74af9e4af1ad59dc4c3311a0edfc380362bfb60498552b546c'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def exact(path, expected=None):
    raw = Path(path).read_bytes()
    if expected:
        assert sha(raw) == expected, (str(path), sha(raw), expected)
    return raw


def describe(path, raw=None):
    raw = exact(path) if raw is None else raw
    return {'path': str(path), 'sha256': sha(raw), 'bytes': len(raw)}


def save(path, value):
    temporary = path.with_name(path.name + '.tmp')
    temporary.write_text(json.dumps(value, indent=2) + '\n')
    temporary.replace(path)


def main():
    before = OUT / 'manifest.before_gate6.json'
    before_raw = exact(before if before.exists() else OUT/'manifest.json', OLD_MANIFEST)
    old_missing_raw = exact(OUT/'missing_objects.json', OLD_MISSING)
    manifest = json.loads(before_raw)
    missing = {row['module']: row for row in json.loads(old_missing_raw)['modules']}
    assert len(missing) == 36
    old_raw = exact(OLD, '8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d')
    old = json.loads(old_raw)
    assert old['status'] == 'passed' and old['phases']['kernel_replay']['status'] == 'passed'
    assert old['toolchain'] == TOOLCHAIN
    artifact_raw = exact(GATE6/'original_artifact.zip', ARTIFACT_SHA)
    intake_raw = exact(GATE6/'artifact_intake.json', 'd4abaa884447bbee6c0586ef7b0fce64f105d124c15ae9227a59800f40ddd5ca')
    intake = json.loads(intake_raw)
    comparison_raw = exact(GATE6/'historical_dependency_comparison.json', 'b26f91139ecaeb1f01f1eacc95f8d0d8df9561e1f2906f624bde85c698d83e2e')
    comparison = json.loads(comparison_raw)
    cache_raw = exact(CACHE/'import_cache_manifest.json', '29250347a0e6ffa2ef3926af6a4eec9a49b24a35e36dd6072b4bc5160a121f0a')
    cache = json.loads(cache_raw)
    report_raw = exact(GATE6/'serotine8-nongrowth-overflow-verification.json', intake['report_sha256'])
    report = json.loads(report_raw)
    assert intake['status'] == 'EXACT_ORIGINAL_ARTIFACT_AND_ALL_EXPORTED_FILES_MATCH'
    assert intake['artifact_id'] == 17793551454 and intake['workflow_run'] == 51648490216
    assert intake['artifact_sha256'] == ARTIFACT_SHA and intake['artifact_bytes'] == len(artifact_raw)
    assert report['status'] == 'passed' and report['toolchain'] == TOOLCHAIN
    assert report['source_commit'] == cache['report_source_commit'] == intake['source_commit']
    assert cache['status'] == 'exported' and cache['toolchain'] == TOOLCHAIN and not cache['errors']
    assert cache['dependency_count'] == 37
    entries = {row['module']: row for row in cache['modules']}
    historical_names = {row['module'] for row in comparison['rows']}
    assert len(historical_names) == 37 and historical_names == {n for n, r in entries.items() if not r['root']}
    assert set(missing) < historical_names
    assert all(row['source_matches'] and row['key_matches'] and row['historical_key_present'] for row in comparison['rows'])
    scanner_path = ROOT/'evidence/gate_tools/lean_source.py'
    exact(scanner_path, '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
    spec = importlib.util.spec_from_file_location('gate6_intake_source', scanner_path)
    policy = importlib.util.module_from_spec(spec); spec.loader.exec_module(policy)
    checked = {}
    with zipfile.ZipFile(GATE6/'original_artifact.zip') as archive:
        assert archive.read('nongrowth-import-closure/import_cache_manifest.json') == cache_raw
        assert archive.read('serotine8-nongrowth-overflow-verification.json') == report_raw
        for name in sorted(historical_names):
            row = entries[name]; payload = {}; files = {}
            for role in ['source', 'object', 'trace']:
                pin = row['files'][role]; path = CACHE/pin['path']
                raw = exact(path, pin['sha256']); assert len(raw) == pin['bytes']
                assert archive.read('nongrowth-import-closure/'+pin['path']) == raw
                payload[role] = raw; files[role] = describe(path, raw)
            source_sha = sha(payload['source'])
            key = sha(TOOLCHAIN.encode()+payload['object']+payload['trace'])
            assert source_sha == old['source_modules_sha256'][name] == report['source_modules_sha256'][name] == row['source_sha256']
            assert key == old['phases']['kernel_replay']['accepted_module_keys'][name] == row['computed_object_trace_key']
            imports = policy.imports(payload['source'].decode())
            assert set(imports) == set(row['imports']+row['external_imports'])
            if name in missing:
                assert source_sha == missing[name]['source']['sha256']
                assert key == missing[name]['acceptance']['original_accepted_kernel_key']
            checked[name] = {'module': name, 'files': files, 'imports': imports,
                             'computed_kernel_key': key, 'original_accepted_kernel_key': key,
                             'source_matches_original_92af': True, 'key_matches_original_92af': True,
                             'actual_bytes_match_original_artifact': True}
    if not before.exists():
        before.write_bytes(before_raw)
    recovery_dir = OUT/'gate6'; recovery_dir.mkdir(exist_ok=True)
    for name, raw in [('artifact_intake.json', intake_raw), ('historical_dependency_comparison.json', comparison_raw),
                      ('import_cache_manifest.json', cache_raw), ('canonical_verification.json', report_raw)]:
        (recovery_dir/name).write_bytes(raw)
    for name in missing:
        found = checked[name]; row = manifest['modules'][name]
        row['previous_status'] = row['status']
        row.update(status='EXACT_ORIGINAL_ACCEPTED_SOURCE_OBJECT_TRACE_RECOVERED',
                   source=found['files']['source'], object=found['files']['object'], trace=found['files']['trace'])
        row['acceptance'] = {'status': 'EXACT_ORIGINAL_FULL_GATE_SOURCE_OBJECT_TRACE_REUSE',
                             'original_accepted_kernel_key': found['original_accepted_kernel_key'],
                             'computed_kernel_key': found['computed_kernel_key'],
                             'original_receipt_sha256': sha(old_raw), 'original_source_commit': old['source_commit'],
                             'receipt_publication_commit': '06cb407aabc0d84d11b574b14bdc66c34f7188d5',
                             'recovery_artifact_id': 17793551454, 'recovery_artifact_sha256': ARTIFACT_SHA,
                             'recovery_workflow_run': 51648490216, 'recovery_source_commit': intake['source_commit'],
                             'new_compiler_invocations': 0, 'new_replay_invocations': 0}
    overlay = Path(tempfile.mkdtemp(prefix='p196-r20-actual-dependencies-gate6-'))
    overlay.chmod(0o700); staged = {}; linked = 0; copied = 0; copied_bytes = 0
    earlier_own_overlay = Path('/tmp/p196-r20-complete-core-prepare-l4wu4tdg/work')
    for name, row in manifest['modules'].items():
        if row['object'] is None:
            continue
        bindings = {}
        for role, extension in [('source', '.lean'), ('object', '.olean'), ('trace', '.trace')]:
            pin = row.get(role)
            if pin is None:
                continue
            origin = Path(pin['path'])
            # Reuse the already owned identical temporary six-module overlay when present.
            own_candidate = earlier_own_overlay/(name.replace('.','/')+extension)
            if own_candidate.exists() and sha(own_candidate.read_bytes()) == pin['sha256']:
                origin = own_candidate
            raw = exact(origin, pin['sha256'])
            target = overlay/(name.replace('.','/')+extension)
            target.parent.mkdir(parents=True, exist_ok=True)
            assert not any(p.is_symlink() for p in [target, *target.parents])
            try:
                os.link(origin, target); method = 'hardlink'; linked += 1
            except OSError as error:
                if error.errno != 18:
                    raise
                target.write_bytes(raw); method = 'copy'; copied += 1; copied_bytes += len(raw)
            exact(target, pin['sha256'])
            bindings[role] = {**describe(target, raw), 'origin': str(origin), 'method': method}
        row['overlay_files'] = bindings; staged[name] = bindings
    assert len(staged) == 47
    for name in staged:
        required = [n for n in manifest['modules'][name]['imports'] if n.startswith('P196.')]
        assert set(required) <= set(staged), (name, required)
    assert sha(exact(OUT/'missing_objects.json')) == OLD_MISSING
    assert sha(exact(before)) == OLD_MANIFEST
    actual_source = Path(manifest['modules'][manifest['target']]['source']['path'])
    exact(actual_source, manifest['target_source_sha256'])
    recovery = {'schema': 'p196-serotine20-gate6-historical-dependency-reuse-v1',
                'status': 'ALL_36_PREVIOUS_GAPS_RECOVERED_WITH_ORIGINAL_ACCEPTANCE',
                'artifact': describe(GATE6/'original_artifact.zip', artifact_raw), 'artifact_id': 17793551454,
                'workflow_run': 51648490216, 'recovery_source_commit': intake['source_commit'],
                'original_full_receipt': describe(OLD, old_raw),
                'checked_historical_modules': checked, 'checked_historical_count': 37,
                'previously_missing_count': 36, 'resolved_previous_modules': sorted(missing),
                'overlay_root': str(overlay), 'overlay_module_count': len(staged),
                'hardlinked_files': linked, 'copied_files': copied, 'copied_bytes': copied_bytes,
                'new_proof_credit': 0, 'native_commands_launched': 0, 'compiler_invocations': 0,
                'replay_invocations': 0, 'remote_actions': 0, 'archive_members_extracted': 0,
                'scope': 'Identity restoration of old accepted bytes only. Historical proof credit retained; no new mathematical gate.'}
    save(OUT/'gate6_reuse_evidence.json', recovery)
    manifest['status'] = 'EXTERNAL_ACCEPTED_DEPENDENCY_CLOSURE_COMPLETE_OWN_SOURCE_GATES_SEPARATE'
    manifest['missing_object_modules'] = []
    manifest['available_accepted_modules'] = sorted(staged)
    manifest['counts']['accepted_objects_available'] = 47
    manifest['counts']['accepted_source_old_objects_missing'] = 0
    manifest['external_dependency_closure_ready'] = True
    manifest['external_overlay_root'] = str(overlay)
    manifest['external_overlay_real_directories'] = True
    manifest['own_source_gate_status'] = 'No owned Basic/Profiles/Actual proof status was changed or inferred by this dependency intake.'
    manifest['historical_gap_snapshots'] = [describe(before, before_raw), describe(OUT/'missing_objects.json', old_missing_raw)]
    manifest['historical_gap_snapshots_unchanged'] = True
    manifest['gate6_recovery'] = describe(OUT/'gate6_reuse_evidence.json')
    manifest['decision_boundary'] = 'All47 external accepted dependencies are available and staged. Actual acceptance and any owned-source regrouping remain separate from this identity intake.'
    save(OUT/'manifest.json', manifest)
    print(json.dumps({'status': manifest['status'], 'recovered_previous_missing': 36,
                      'checked_old_source_and_key_pairs': 37, 'external_modules_staged': len(staged),
                      'overlay_root': str(overlay), 'hardlinked_files': linked, 'copied_files': copied,
                      'copied_bytes': copied_bytes, 'manifest_sha256': sha(exact(OUT/'manifest.json')),
                      'recovery_evidence_sha256': sha(exact(OUT/'gate6_reuse_evidence.json')),
                      'historical_manifest_sha256': OLD_MANIFEST, 'historical_missing_sha256': OLD_MISSING,
                      'native_commands_launched': 0}, indent=2))


if __name__ == '__main__':
    main()
