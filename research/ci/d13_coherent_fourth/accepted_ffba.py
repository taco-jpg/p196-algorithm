#!/usr/bin/env python3
"""Restore eight accepted original-author pairs without compilation or replay."""
from pathlib import Path, PurePosixPath
import hashlib, json, os, stat, zipfile

FOURTH = 'P196.UniformCapLeftTailDynamics.FourthTail'
FRAME = 'P196.N76WidthFourExclusion.WidthFourFrames'
ORIGINAL_AUTHOR_SOURCE = '99940b2a6cf8f2b5749e566831636d5972abd2850480583ab5f40466d73f7911'
ORIGINAL_AUTHOR_OBJECT = '94adc0f1e265b399aec5e63dd2aaabcce57809bf4b8cca07a2a2a25ff6fdb85e'
CANONICAL_SOURCE = '7842663ed80001f9fa893720c91d851ad7e74b308aa07426fdc82b92bcdcb4bc'
CANONICAL_OBJECT = 'dc51d81f55ec0711991c9a4f102a0cae421bee83b0514e0abe1e2be746e9972f'
FROZEN_RETURNING = 'fb86be33b91ea6a07f528be14e2416d53ce57d0eebcb58ab28044965c438f428'
OLD_FOUR = {
    'P196.UniformLeftTemporal.SecondTail',
    'P196.UniformLeftTailTemporal.Countermodel',
    'P196.UniformCapGluing.LeftTail',
    'P196.UniformLeftTemporal.Relation',
}
MAX_SELECTED_OBJECT_BYTES = 64 * 1024 * 1024

def digest(data): return hashlib.sha256(data).hexdigest()

def relative(member):
    p = PurePosixPath(member)
    assert member and not p.is_absolute() and '..' not in p.parts and '\\' not in member
    return p

def checked_file(path, binding):
    path = Path(path)
    assert path.is_file() and not path.is_symlink()
    assert Path.cwd().resolve() in path.resolve().parents
    data = path.read_bytes()
    assert len(data) == binding['bytes'] and digest(data) == binding['sha256']
    return data

def write_new(path, data):
    path = Path(path)
    assert not path.exists()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as out: out.write(data)
    path.chmod(0o444)

def triple(row):
    return {k: row[k] for k in ('source_sha256', 'object_sha256', 'imports')}

def baseline(c):
    s = c['accepted_ffba']['baseline_source_pins']
    data = checked_file(s['path'], s)
    old = json.loads(data)
    assert len(old['modules']) == 132 and len(old['files']) == 444
    assert old['target_order'] == [
        'P196.UniformSixRelaxationProbe.SharedPredecessorSix',
        'P196.UniformSixRelaxationProbe.EvenSixRowHiddenTurn']
    for key in ('base', 'delta', 'artifact_recovery', 'restored_files',
                'accepted_portable', 'accepted_local_pairs'):
        assert c[key] == old[key], ('Original transport/context changed', key)
    for name, binding in old['modules'].items():
        assert c['modules'][name] == binding, ('Accepted132 binding changed', name)
    for member, binding in old['files'].items():
        assert c['files'][member] == binding, ('Original444 file binding changed', member)
    assert set(c['modules']) - set(old['modules']) == set(c['accepted_ffba']['selected'])
    assert len(c['modules']) == 140 and len(c['accepted_ffba']['selected']) == 8
    assert len(c['targets']) == 1 and len(c['new_sources']) == 1
    expected = dict(old['files'])
    for name in c['accepted_ffba']['selected']:
        b = c['modules'][name]
        for key in ('source', 'object'):
            assert b[key] not in expected
            expected[b[key]] = c['files'][b[key]]
    target = c['targets'][c['target_order'][0]]
    expected[target['source']] = c['files'][target['source']]
    assert expected == c['files'] and len(expected) == 461
    return old

def material(c, audit_axioms):
    spec = c['accepted_ffba']
    root = Path(*relative(spec['public_root']).parts)
    blobs = {member: checked_file(root.joinpath(*relative(member).parts), binding)
             for member, binding in spec['files'].items()}
    records = spec['records']
    author = json.loads(blobs[records['author145']])
    authoritative = json.loads(blobs[records['author153']])
    canonical = json.loads(blobs[records['canonical222']])
    restored = json.loads(blobs[records['restore_map']])
    assert author['status'] == 'READY_TWO_NEW_TARGETS_ONLY'
    assert author['frame_environment'] == 'AUTHOR_99940'
    assert author['dependency_count'] == len(author['dependencies']) == 145
    assert author['established_inputs_rebuilt'] == 0 and author['established_inputs_replayed'] == 0
    assert len(authoritative['author_source_object_bindings']) == 153
    reuse = json.loads(blobs[records['reuse_basis']])
    assert reuse['status'] == 'RECORDED_ORIGINAL_ACCEPTANCE_WITH_EXPLICIT_RAW_ARCHIVAL_GAPS'
    assert set(reuse['historical_acceptance_with_raw_receipt_gap']) == OLD_FOUR
    assert reuse['unrecovered_frozen_manifest'] == {
        'sha256': FROZEN_RETURNING, 'raw_bytes_recovered': False,
        'binding_retained_in_original_author145': True}
    assert records.get('frozen_returning') is None
    assert set(spec['raw_receipt_gaps']) == OLD_FOUR
    owner = blobs[records['owner_publication']].decode('utf-8')
    assert digest(blobs[records['owner_publication']]) == reuse['owner_confirmation']['body_sha256']
    assert reuse['owner_confirmation']['comment_id'] == 8039511694
    assert FROZEN_RETURNING not in spec.get('recovered_raw_receipt_hashes', [])
    lineage = json.loads(blobs[records['historical_lineage']])
    historical = {row['module']: row for row in lineage['records']}
    extended = json.loads(blobs[records['extended']])
    projection = json.loads(blobs[records['author93_projection']])
    assert digest(blobs[records['author93_projection']]) == reuse['original_author_context']['projection_sha256']
    old = baseline(c)
    oldmaster = json.loads(blobs[records['baseline_master']])
    assert oldmaster['status'] == 'passed'
    assert oldmaster['modules'] == old['modules']
    assert oldmaster['manifest_sha256'] == spec['baseline_source_pins']['sha256']
    assert oldmaster['source_commit'] == spec['baseline_source_commit']
    expected_author = {'source_sha256': ORIGINAL_AUTHOR_SOURCE,
                       'object_sha256': ORIGINAL_AUTHOR_OBJECT,
                       'imports': c['modules'][FRAME]['imports']}
    assert triple(c['modules'][FRAME]) == expected_author
    reached = set()
    def visit(name):
        if not name.startswith('P196.') or name in reached: return
        assert name in c['modules']
        reached.add(name)
        row = c['modules'][name]
        historical_row = author['dependencies'][name]
        assert row['source_sha256'] == historical_row['source_sha256']
        assert row['object_sha256'] == historical_row['object_sha256']
        assert [d for d in row['imports'] if d.startswith('P196.')] == historical_row['imports'], ('Original author145 project-import mismatch', name)
        assert triple(row) == triple(authoritative['author_source_object_bindings'][name]), ('Author153 mismatch', name)
        for dependency in row['imports']: visit(dependency)
    visit(FOURTH)
    assert len(reached) == 93 and reached == set(spec['fourth_closure_including_self'])
    assert set(projection) == reached
    assert all(triple(c['modules'][name]) == projection[name] for name in reached)
    assert len(reached & set(old['modules'])) == 85
    canonical_rows = {r['module']: r for r in canonical['modules']}
    mismatches = [n for n in reached if triple(canonical_rows[n]) != triple(c['modules'][n])]
    assert mismatches == [FRAME]
    assert canonical_rows[FRAME]['source_sha256'] == CANONICAL_SOURCE
    assert canonical_rows[FRAME]['object_sha256'] == CANONICAL_OBJECT
    assert restored['does_not_recompile_or_promote_any_theorem'] is True
    restored_rows = {r['module']: r for r in restored['modules']}
    selected_records = []
    for name in spec['selected']:
        row = c['modules'][name]; ar = author['dependencies'][name]
        rr = restored_rows[name]
        assert rr['source_sha256'] == row['source_sha256']
        assert rr['object_sha256'] == row['object_sha256']
        assert rr['object_path'] == 'objects/' + row['object_sha256'] + '.olean'
        assert digest(blobs[spec['sources'][name]]) == row['source_sha256']
        if name in OLD_FOUR:
            assert ar['frozen_returning_binding'] is True
            assert {'kind': 'frozen_accepted_returning_closure', 'manifest_sha256': FROZEN_RETURNING} in ar['verified_evidence']
            if name.endswith('.SecondTail') or name.endswith('.Countermodel'):
                key = name.rsplit('.', 1)[1]
                legacy = extended[key]
                assert legacy['module'] == name and legacy['imported_existing_result'] is True
                assert legacy['source_sha256'] == row['source_sha256']
                assert legacy['olean_sha256'] == row['object_sha256']
                assert legacy['receipt_sha256'] == spec['raw_receipt_gaps'][name]['historical_receipt_sha256']
                assert [a['name'] for a in legacy['steps']] == ['compile', 'official_kernel_replay']
                assert all(a['exit_code'] == 0 for a in legacy['steps'])
                assert historical[name]['status'] == 'HISTORICAL_COMPILE_REPLAY_SOURCE_AND_OBJECT_HASH_BOUND'
                assert historical[name]['source_sha256'] == row['source_sha256']
                assert historical[name]['olean_sha256'] == row['object_sha256']
                assert set(legacy['axioms'])
                assert all(set(axioms) <= {'propext', 'Quot.sound', 'Classical.choice'}
                           for axioms in legacy['axioms'].values())
                if key == 'Countermodel':
                    assert len(legacy['historical_dependency_pairs']) == 85
                    assert all(v['matches'] for v in historical[name]['historical_dependency_checks'])
                    for dependency in legacy['historical_dependency_pairs']:
                        current = c['modules'][dependency['module']]
                        assert dependency['source_sha256'] == current['source_sha256']
                        assert dependency['olean_sha256'] == current['object_sha256']
            elif name.endswith('.LeftTail'):
                legacy = historical[name]
                assert legacy['status'] == 'HISTORICAL_COMPILE_REPLAY_SOURCE_AND_OBJECT_HASH_BOUND'
                assert legacy['source_sha256'] == row['source_sha256']
                assert legacy['olean_sha256'] == row['object_sha256']
                assert legacy['matches_initial_source_copy'] and legacy['matches_initial_binary_copy']
            else:
                assert name == 'P196.UniformLeftTemporal.Relation'
                publication = blobs[records['second_relation_publication']].decode('utf-8')
                assert row['source_sha256'] in publication and row['object_sha256'] in publication
            evidence_kind = 'RECORDED_ORIGINAL_AUTHOR_ACCEPTANCE_WITH_RAW_RECEIPT_ARCHIVAL_GAP'
        else:
            pins = spec['original_receipts'][name]
            raw_bytes = blobs[pins['receipt']]; raw = json.loads(raw_bytes)
            assert raw['module'] == name and raw['passed'] and raw['source_unchanged']
            assert raw['source_sha256'] == row['source_sha256']
            assert raw['olean_sha256'] == row['object_sha256']
            assert raw['lean_sha256'] == c['expected_compiler_sha256']
            assert raw['checker_sha256'] == c['expected_checker_sha256']
            assert raw['axiom_audit_passed'] and set(raw['axioms'])
            assert [a['name'] for a in raw['steps']] == ['compile', 'official_kernel_replay']
            assert all(a['exit_code'] == 0 for a in raw['steps'])
            compile_log = blobs[pins['compile_log']]
            replay_log = blobs[pins['replay_log']]
            assert digest(compile_log) == raw['steps'][0]['log_sha256']
            assert digest(replay_log) == raw['steps'][1]['log_sha256']
            assert audit_axioms(compile_log.decode('utf-8'), list(raw['axioms'])) == raw['axioms']
            assert {'kind': 'complete_local_receipt', 'path': pins['original_receipt_path'],
                    'sha256': digest(raw_bytes)} in ar['verified_evidence']
            evidence_kind = 'ORIGINAL_COMPILE_OFFICIAL_REPLAY_AND_PRINTED_AXIOM_RECEIPT'
        selected_records.append({'module': name, **triple(row), 'evidence_kind': evidence_kind,
                                 'raw_receipt_recovered': name not in OLD_FOUR,
                                 'original_records_rewritten': False,
                                 'new_compilation_performed': False, 'new_replay_performed': False})
    return old, blobs, selected_records

def check_files(c, out, old_helper):
    old_helper['check_files'](baseline(c), out)
    spec = c['accepted_ffba']
    root = Path(*relative(spec['public_root']).parts)
    evidence = out / 'original-author-accepted-evidence'
    for member, binding in spec['files'].items():
        data = checked_file(root.joinpath(*relative(member).parts), binding)
        copied = evidence.joinpath(*relative(member).parts)
        assert copied.is_file() and not copied.is_symlink()
        assert copied.read_bytes() == data
    transport = out.parent / (out.name + '-transport')
    archive = transport / ('accepted-' + str(spec['artifact']['artifact_id']) + '.zip')
    assert archive.is_file() and not archive.is_symlink()
    assert archive.stat().st_size == spec['artifact']['zip_bytes']
    assert digest(archive.read_bytes()) == spec['artifact']['zip_sha256']

def stage(c, out, old_helper, original_stage, audit_axioms, download_artifact):
    old, blobs, selected_records = material(c, audit_axioms)
    payload, base_zip, delta_zip = old_helper['stage'](old, out, original_stage, audit_axioms)
    spec = c['accepted_ffba']
    evidence = out / 'original-author-accepted-evidence'
    for member, data in blobs.items(): write_new(evidence.joinpath(*relative(member).parts), data)
    transport = out.parent / (out.name + '-transport')
    archive_path = transport / ('accepted-' + str(spec['artifact']['artifact_id']) + '.zip')
    result = {'status': 'running', 'method': 'COPY_ONLY_ORIGINAL_AUTHOR_CONTEXT_REUSE',
              'original_context': 'AUTHOR_99940', 'dependency_compiler_calls': 0,
              'dependency_replay_calls': 0, 'canonical_substitution': False,
              'raw_receipt_archival_gaps': spec['raw_receipt_gaps'],
              'missing_frozen_returning_manifest_sha256': FROZEN_RETURNING,
              'missing_frozen_returning_manifest_recovered': False,
              'original_records_rewritten': False, 'original_process_paths_changed': False,
              'pairs': [], 'artifact': spec['artifact']}
    receipt = out / 'original-author-pair-recovery.json'
    def save():
        temporary = receipt.with_suffix('.json.tmp')
        temporary.write_text(json.dumps(result, indent=2) + '\n')
        temporary.replace(receipt)
    save()
    try:
        download_artifact(spec['artifact'], archive_path)
        with zipfile.ZipFile(archive_path) as archive:
            names = archive.namelist()
            assert len(names) == len(set(names)), 'Duplicate inventory ZIP member'
            for row in selected_records:
                name = row['module']; binding = c['modules'][name]
                member = 'objects/' + binding['object_sha256'] + '.olean'
                assert str(relative(member)) == member
                info = archive.getinfo(member)
                assert not info.is_dir() and not (info.flag_bits & 1)
                assert not stat.S_ISLNK(info.external_attr >> 16)
                assert 0 < info.file_size <= MAX_SELECTED_OBJECT_BYTES
                data = archive.read(info)
                assert len(data) == info.file_size and digest(data) == binding['object_sha256']
                pinned_size = c['files'][binding['object']]['bytes']
                assert pinned_size is None or pinned_size == len(data)
                source = blobs[spec['sources'][name]]
                assert digest(source) == binding['source_sha256']
                assert len(source) == c['files'][binding['source']]['bytes']
                write_new(payload.joinpath(*relative(binding['source']).parts), source)
                write_new(payload.joinpath(*relative(binding['object']).parts), data)
                result['pairs'].append({**row, 'source_bytes': len(source),
                                        'object_bytes': len(data), 'artifact_member': member})
                save()
        target = c['targets'][c['target_order'][0]]
        member = target['source']; spec_source = c['new_sources'][member]
        assert spec_source['public_source_path'] == target['public_source_path']
        source = checked_file(Path(*relative(target['public_source_path']).parts), spec_source)
        assert digest(source) == target['source_sha256']
        write_new(payload.joinpath(*relative(member).parts), source)
        actual = {p.relative_to(payload).as_posix() for p in payload.rglob('*') if p.is_file()}
        assert actual == set(c['files']) and len(actual) == 461
        assert all(not (payload / b['object']).exists() for b in c['targets'].values())
        check_files(c, out, old_helper)
        result.update(status='passed', exact_context_pairs=140, input_file_count=461,
                      fourth_author_closure_size=93, reachable_project_imports=127)
        save()
        return payload, base_zip, delta_zip
    except BaseException as error:
        result.update(status='failed', error_type=type(error).__name__, error=str(error))
        save()
        raise
