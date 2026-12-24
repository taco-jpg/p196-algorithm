#!/usr/bin/env python3
"""Copy-only restoration of the accepted 148-pair context from one pinned artifact."""
from pathlib import Path, PurePosixPath
import hashlib, json, os, runpy, stat, zipfile
CONTEXT_SHA = '4a1ce70ca7330687576d066ef89d431e97e90dd4c74a2e13618d3286ade13ba9'
MASTER_SHA = '91d89bc831f19e62a9f744c537bfe5253a19fab01724217460947a0701df62d9'
FREE = 'P196.UniformSixRelaxationProbe.EvenEightSixteenFreeInlets'
PROJECTION = 'P196.UniformSixRelaxationProbe.FiniteNewMaskProjection'
LAST = 'P196.UniformSixRelaxationProbe.EvenEightSixteenLastInlet'
OLD_LAST_SHA = 'bf378859411c4a64f903346cb2055b389f58563f1862e31b73e933dd2b20f08d'
NEW_LAST_SHA = '1dba78ca76468431613bb1ecd1eb2fb81a9eb22d5850cf289d2a5e95406c137f'
def digest(data): return hashlib.sha256(data).hexdigest()
def safe(name):
    p = PurePosixPath(name)
    assert name and '\\' not in name and not p.is_absolute() and '..' not in p.parts
    assert p.as_posix() == name.rstrip('/')
    return p
def checked(data, pin):
    assert len(data) <= 32 * 1024**2
    assert pin.get('bytes') is None or len(data) == pin['bytes']
    assert digest(data) == pin['sha256']
    return data
def public(repo, pin):
    p = repo.joinpath(*safe(pin['path']).parts)
    assert p.is_file() and not p.is_symlink()
    return checked(p.read_bytes(), pin)
def put(root, name, data):
    p = root.joinpath(*safe(name).parts)
    p.parent.mkdir(parents=True, exist_ok=True)
    assert not p.exists() and not p.is_symlink()
    with p.open('xb') as f: f.write(data)
    p.chmod(0o444)
def restore(c, repo, out, download, sha):
    context_data = public(repo, c['accepted_context'])
    assert digest(context_data) == CONTEXT_SHA
    ctx = json.loads(context_data)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 148
    assert len(ctx['files']) == 477
    oldroot = Path(os.environ['RUNNER_TEMP']) / 'd13-free-inlets-projection'
    assert str(oldroot) == '/home/runner/work/_temp/d13-free-inlets-projection'
    assert not oldroot.exists(), 'Never overwrite the original-path restoration'
    oldroot.mkdir()
    spec = c['artifact']
    assert spec['artifact_id'] == 17797994107 and spec['run_id'] == 51659418978
    assert spec['zip_bytes'] == 44338989
    assert spec['zip_sha256'] == '779f97a9f78f9c1edc65a1da7ac34bd9551bec6b4300c0e0c1c9a86aafe6c7bf'
    archive_path = out / 'accepted148-artifact.zip'
    download(spec, archive_path)
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        assert len(infos) <= 4096 and len(infos) == len({i.filename for i in infos})
        assert sum(i.file_size for i in infos) <= 1024**3
        lookup = {}
        for i in infos:
            safe(i.filename)
            assert not stat.S_ISLNK(i.external_attr >> 16) and not (i.flag_bits & 1)
            assert i.file_size <= 256 * 1024**2
            lookup[i.filename] = i
        selections = {'payload/' + n: b for n, b in ctx['files'].items()}
        selections.update(c['original_raw_files'])
        assert len(selections) == 509
        for name, pin in selections.items():
            assert name in lookup and not lookup[name].is_dir()
            assert lookup[name].file_size <= 32 * 1024**2
            put(oldroot, name, checked(archive.read(name), pin))
    for name, pin in c['original_publication_files'].items():
        put(oldroot, name, public(repo, pin))
    master = json.loads((oldroot / 'strict-object-verification.json').read_text())
    assert sha(oldroot / 'strict-object-verification.json') == MASTER_SHA
    assert master['status'] == 'failed' and master['completed_targets'] == [FREE, PROJECTION]
    pins = json.loads((oldroot / 'source_pins.json').read_text())
    assert master['manifest_sha256'] == sha(oldroot / 'source_pins.json')
    assert pins['modules'] == master['modules'] and len(master['modules']) == 146
    assert pins['target_order'] == [FREE, PROJECTION, LAST]
    assert master['compiler_sha256'] == c['expected_compiler_sha256']
    assert master['checker_sha256'] == c['expected_checker_sha256']
    assert master['checker_commit'] == c['checker_source_commit']
    assert set(ctx['modules']) == set(master['modules']) | {FREE, PROJECTION}
    for name, row in master['modules'].items(): assert ctx['modules'][name] == row
    receipt_manifest = json.loads((oldroot / 'receipt_manifest.json').read_text())
    assert receipt_manifest['status'] == 'failed'
    for name, expected in receipt_manifest['sha256'].items():
        assert sha(oldroot / name) == expected
    publisher_path = repo / c['publication_helper']['path']
    assert sha(publisher_path) == c['publication_helper']['sha256']
    publisher = runpy.run_path(str(publisher_path), run_name='accepted148_publication_verifier')
    original_inputs = publisher['Inputs'](oldroot)
    assert original_inputs.document('source_pins.json', master['manifest_sha256']) == pins
    assert original_inputs.document('strict-object-verification.json', MASTER_SHA) == master
    for index, name in enumerate([FREE, PROJECTION]):
        checked_row = publisher['new_target'](original_inputs, pins, master, name)
        assert checked_row is not None
        row, actual = ctx['modules'][name], master['targets'][name]
        assert row['source_sha256'] == actual['source_sha256']
        assert row['object_sha256'] == actual['object_sha256']
        assert row['source'] == pins['targets'][name]['source']
        assert row['object'] == pins['targets'][name]['object']
        assert row['imports'] == pins['targets'][name]['imports']
        assert row['provenance']['selector'] == ['targets', name]
        assert row['provenance']['master_sha256'] == MASTER_SHA
        assert row['provenance']['target_sha256'] == sha(oldroot / ('target-' + str(index) + '.json'))
    failed = json.loads((oldroot / 'target-2.json').read_text())
    assert failed == master['targets'][LAST] and failed['status'] == 'failed'
    assert failed['stage'] == 'strict_compile' and failed['source_sha256'] == OLD_LAST_SHA
    assert failed['build'] == json.loads((oldroot / 'strict-build-2.json').read_text())
    assert failed['build'] in master['actions'] and failed['build']['exit_code'] == -9
    assert (oldroot / 'strict-build-2.log').read_bytes() == b''
    assert all(k not in failed for k in ['object_sha256', 'replay', 'endpoint_audit'])
    assert LAST not in ctx['modules']
    payload = out / 'payload'
    assert not payload.exists()
    payload.mkdir()
    for name in ctx['files']:
        target = payload.joinpath(*safe(name).parts)
        target.parent.mkdir(parents=True, exist_ok=True)
        os.link(oldroot / 'payload' / name, target)
    replacements = []
    for name in c['target_order']:
        target = c['targets'][name]
        source = public(repo, {'path': target['public_source_path'],
                              'sha256': target['source_sha256'], 'bytes': target['source_bytes']})
        dest = payload / target['source']
        if target['source'] in ctx['files']:
            assert name == LAST and c['lane'] == 'last_binary'
            old = dest.read_bytes()
            assert digest(old) == OLD_LAST_SHA and len(old) == 30941
            assert digest(source) == NEW_LAST_SHA
            delta = json.loads(public(repo, c['last_source_delta']))
            text = old.decode()
            for item in delta['replacements']:
                assert text.count(item['before']) == 1
                text = text.replace(item['before'], item['after'])
            assert text.encode() == source
            for item in reversed(delta['replacements']):
                assert text.count(item['after']) == 1
                text = text.replace(item['after'], item['before'])
            assert text.encode() == old
            history = 'history/EvenEightSixteenLastInlet.bf378.lean'
            put(payload, history, old)
            dest.unlink()
            replacements.append({'module': name, 'old_sha256': OLD_LAST_SHA,
                                 'new_sha256': NEW_LAST_SHA, 'old_source_preserved': history,
                                 'accepted_pair_replaced': False})
        else:
            assert not dest.exists()
        put(payload, target['source'], source)
    expected = dict(ctx['files'])
    for item in c['targets'].values():
        expected[item['source']] = {'sha256': item['source_sha256'], 'bytes': item['source_bytes']}
    if c['lane'] == 'last_binary':
        expected['history/EvenEightSixteenLastInlet.bf378.lean'] = {'sha256': OLD_LAST_SHA, 'bytes': 30941}
    assert expected == c['files']
    for name, row in ctx['modules'].items():
        assert sha(payload / row['source']) == row['source_sha256']
        assert sha(payload / row['object']) == row['object_sha256']
    def unchanged():
        original_inputs.unchanged()
        for name, pin in ctx['files'].items():
            path = oldroot / 'payload' / name
            assert sha(path) == pin['sha256']
            assert pin.get('bytes') is None or path.stat().st_size == pin['bytes']
        for name, pin in {**c['original_raw_files'], **c['original_publication_files']}.items():
            assert sha(oldroot / name) == pin['sha256']
        assert sha(archive_path) == spec['zip_sha256']
    unchanged()
    recovery = {
        'status': 'EXACT_148_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
        'artifact_id': spec['artifact_id'], 'artifact_sha256': spec['zip_sha256'],
        'artifact_bytes': spec['zip_bytes'], 'accepted_context_sha256': CONTEXT_SHA,
        'original_master_sha256': MASTER_SHA, 'original_master_status': master['status'],
        'original_completed_targets': master['completed_targets'],
        'copied_original_pairs': 148, 'copied_original_payload_files': 477,
        'original_raw_records': 32, 'publication_records_supplied_separately': 3,
        'original_paths_preserved_under': str(oldroot),
        'failed_source_replacements': replacements,
        'accepted_source_object_records_unchanged': True,
        'dependency_compilations': 0, 'dependency_replays': 0,
        'native_unknown_attempts_preserved': c['interrupted_native_attempts'],
    }
    (out / 'accepted148-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
