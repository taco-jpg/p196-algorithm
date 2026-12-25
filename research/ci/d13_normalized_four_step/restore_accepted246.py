#!/usr/bin/env python3
"""Restore exact accepted245, then one original FourStep pair; never invoke proof tools."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, os, runpy

CONTEXT_SHA = '8d4bb23dfff9d964f4777a68b2735081769e348053eb31e6c87cc2f9dee1ac5e'
BASE245_SHA = '11d11a0d2f741b3e4bf31cd3b663e691a294b6c05e93ff2b31ea59eb17865316'
BASE_HELPER_SHA = '20d059f636a817cbc13174b1ca74a6175c57b1a74f5ca6f066cacb135d1d0f53'
PUBLISHER_SHA = 'bbc69e609a9b98519cda5af1b029ab442c354934fc5405326d55a2ffef72c7f2'
MODULE = 'P196.UniformSixRelaxationProbe.FourStepTurn'
NEW_TARGET = 'P196.UniformSixRelaxationProbe.NormalizedFourStepTurn'
CACHE_MODULES = ['P196.UniformSixRelaxationProbe.SharedThird',
                 'P196.UniformSixRelaxationProbe.OddExtremalTurn']
OBJECT_LIMIT = 32 * 1024**2

def digest(data):
    return hashlib.sha256(data).hexdigest()

def safe(name):
    p = PurePosixPath(name)
    assert name and '\\' not in name and not p.is_absolute() and '..' not in p.parts
    assert p.as_posix() == name
    return p

def restore(c, repo, out, download, sha):
    watched = {}
    def public(pin):
        path = repo.joinpath(*safe(pin['path']).parts)
        assert c['public_files'][pin['path']] == {'sha256': pin['sha256'], 'bytes': pin['bytes']}
        assert path.is_file() and not path.is_symlink()
        data = path.read_bytes()
        assert 0 <= len(data) <= OBJECT_LIMIT
        assert len(data) == pin['bytes'] and digest(data) == pin['sha256']
        watched[path] = (pin['sha256'], pin['bytes'])
        return data
    def put(root, name, data):
        path = root.joinpath(*safe(name).parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        assert not path.exists() and not path.is_symlink()
        with path.open('xb') as stream:
            stream.write(data)
        path.chmod(0o444)
        return path
    def hardlink(src, root, name):
        path = root.joinpath(*safe(name).parts)
        path.parent.mkdir(parents=True, exist_ok=True)
        assert not path.exists() and not path.is_symlink()
        os.link(src, path)
        return path
    def pair_tuple(row):
        return (row['source_sha256'], row['object_sha256'], row['imports'])

    context_raw = public(c['accepted_context'])
    base_raw = public(c['base245_context'])
    assert digest(context_raw) == CONTEXT_SHA and digest(base_raw) == BASE245_SHA
    ctx, base = json.loads(context_raw), json.loads(base_raw)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 246
    assert len(ctx['files']) == 672 and len(base['modules']) == 245 and len(base['files']) == 670
    assert set(ctx['modules']) == set(base['modules']) | {MODULE}
    assert MODULE not in base['modules'] and NEW_TARGET not in ctx['modules']
    for module, row in base['modules'].items():
        assert ctx['modules'][module] == row
    for name, pin in base['files'].items():
        assert ctx['files'][name] == pin
    assert ctx['runtime'] == base['runtime']
    assert ctx['runtime']['compiler_sha256'] == c['expected_compiler_sha256']
    assert ctx['runtime']['checker_sha256'] == c['expected_checker_sha256']
    assert ctx['runtime']['checker_commit'] == c['checker_source_commit']
    row = ctx['modules'][MODULE]
    assert row['new_compilation'] is False
    accepted_files = dict(base['files'])
    for kind in ('source', 'object'):
        assert row[kind] not in accepted_files
        accepted_files[row[kind]] = ctx['files'][row[kind]]
        assert accepted_files[row[kind]] == {'sha256': row[kind + '_sha256'],
                                            'bytes': row[kind + '_bytes']}
    assert accepted_files == ctx['files']

    # The unchanged245 helper stages precisely the one new source and restores
    # only its245 accepted pairs. FourStep is copied from original publication below.
    assert c['target_order'] == [NEW_TARGET] and set(c['targets']) == {NEW_TARGET}
    old_plan = copy.deepcopy(c)
    old_plan['accepted_context'] = c['base245_context']
    old_plan['verified_dependency_count'] = 245
    old_plan['modules'] = base['modules']
    old_plan['files'] = dict(base['files'])
    target = c['targets'][NEW_TARGET]
    assert target['source'] not in old_plan['files']
    old_plan['files'][target['source']] = {
        'sha256': target['source_sha256'], 'bytes': target['source_bytes']}
    assert len(old_plan['files']) == 671
    helper_raw = public(c['base245_restoration_helper'])
    assert digest(helper_raw) == BASE_HELPER_SHA
    original = runpy.run_path(str(repo / c['base245_restoration_helper']['path']),
                             run_name='unchanged_original_accepted245_restore')
    payload, archive_path, recovery245, base_unchanged = original['restore'](
        old_plan, repo, out, download, sha)
    assert recovery245['status'] == 'EXACT_245_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'

    group = json.loads(public(c['accepted_four_step_group']))
    assert group['module'] == MODULE and group['accepted_row'] == row
    assert group['original_dependency_count'] == 132
    assert group['original_master_status'] == 'passed'
    assert group['original_dependency_compilation'] is True
    assert group['original_cache_reconstruction_modules'] == CACHE_MODULES
    publication = json.loads(public(group['publication_manifest']))
    prior_intake = json.loads(public(group['publication_intake']))
    custody = json.loads(public(group['custody']))
    assert custody['accepted_row'] == row
    assert custody['status'] == 'PASS_REUSE_ORIGINAL_PROOF_NO_NEW_DECODE'
    assert prior_intake['status'] == 'ACTUAL_REPORTS_ONLY_PUBLICATION_PASS_ALL25_CLOUD_FILES_REHASHED'
    assert prior_intake['permanent_commit'] == group['original_publication_commit']
    assert prior_intake['publication_manifest_sha256'] == group['publication_manifest']['sha256']
    assert prior_intake['exact_cloud_file_readback_count'] == 25
    assert publication['status'] == 'BYTES_PRESERVED_FROM_EXPLICIT_ACCEPTED_RECEIPTS'
    assert publication['original_gate_status'] == 'passed'
    assert publication['source_commit'] == group['original_source_commit']
    assert publication['publication_helper_sha256'] == PUBLISHER_SHA
    assert set(publication['files']) == set(group['publication_files'])
    published_raw = {}
    for member, pin in group['publication_files'].items():
        assert publication['files'][member] == {'sha256': pin['sha256'], 'bytes': pin['bytes']}
        published_raw[member] = public(pin)
    assert len(published_raw) == 25
    root = Path(group['original_output'])
    assert root == Path('/home/runner/work/_temp/d13-four-step-turn')
    assert root.parent == Path(os.environ['RUNNER_TEMP']).resolve()
    assert root != out and not root.exists() and not root.is_symlink()
    root.mkdir()
    raw_records = {}
    for name, pin in group['records'].items():
        raw_records[name] = public(pin)
        put(root, name, raw_records[name])
    assert len(raw_records) == 17
    for evidence in publication['raw_evidence']:
        original_path = Path(evidence['original_path'])
        name = original_path.relative_to(root).as_posix()
        assert raw_records[name] == published_raw[evidence['file']]
        assert digest(raw_records[name]) == evidence['sha256']
        assert len(raw_records[name]) == evidence['bytes']
    master = json.loads(raw_records['strict-object-verification.json'])
    pins = json.loads(raw_records['source_pins.json'])
    actual = json.loads(raw_records['target-0.json'])
    assert digest(raw_records['strict-object-verification.json']) == group['original_master_sha256']
    assert digest(raw_records['target-0.json']) == group['original_target_sha256']
    assert digest(raw_records['source_pins.json']) == group['original_pins_sha256']
    assert master['manifest_sha256'] == group['original_pins_sha256'] == publication['source_pins_sha256']
    assert publication['original_master_sha256'] == group['original_master_sha256']
    assert master['status'] == 'passed' and master['source_commit'] == group['original_source_commit']
    assert master['dependency_compilation'] is True
    assert master['dependency_replays_repeated'] is False
    assert master['completed_targets'] == pins['target_order'] == [MODULE]
    assert master['targets'][MODULE] == actual
    assert master['modules'] == pins['modules'] and len(master['modules']) == 132
    for name, old in master['modules'].items():
        assert name in base['modules'] and pair_tuple(old) == pair_tuple(base['modules'][name])
    assert master['compiler_sha256'] == c['expected_compiler_sha256']
    assert master['checker_sha256'] == c['expected_checker_sha256']
    assert master['checker_commit'] == c['checker_source_commit']
    assert master['LEAN_NUM_THREADS'] == '1'

    # Only the FourStep encoded object is decoded. Both original reconstructed
    # dependencies are already present in exact accepted245 and are hardlinked.
    spec = publication['published'][MODULE]
    assert spec == group['original_published_spec']
    assert prior_intake['objects'][MODULE]['object_sha256'] == row['object_sha256']
    assert prior_intake['objects'][MODULE]['roundtrip_sha256'] == row['object_sha256']
    assert prior_intake['objects'][MODULE]['roundtrip_bytes'] == row['object_bytes']
    source = public(group['source'])
    encoded = public(group['encoded_object'])
    sidecar = json.loads(public(group['sidecar']))
    assert sidecar == spec
    assert digest(source) == row['source_sha256'] == spec['source_sha256']
    assert len(source) == row['source_bytes'] == spec['source_bytes']
    assert digest(encoded) == spec['base64_sha256'] and len(encoded) == spec['base64_bytes']
    compressed = base64.b64decode(b''.join(encoded.split()), validate=True)
    assert digest(compressed) == spec['gzip_sha256'] and len(compressed) == spec['gzip_bytes']
    with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
        obj = stream.read(OBJECT_LIMIT + 1)
    assert 0 < len(obj) <= OBJECT_LIMIT
    assert len(obj) == row['object_bytes'] == spec['object_bytes']
    assert digest(obj) == row['object_sha256'] == spec['object_sha256'] == spec['roundtrip_sha256']
    src = put(payload, row['source'], source)
    objpath = put(payload, row['object'], obj)
    hardlink(src, root, 'payload/' + row['source'])
    hardlink(objpath, root, 'payload/' + row['object'])
    assert actual['source'] == str(root / 'payload' / row['source'])
    assert actual['object'] == str(root / 'payload' / row['object'])
    publisher_raw = public(c['publication_helper'])
    assert digest(publisher_raw) == PUBLISHER_SHA
    publisher = runpy.run_path(str(repo / c['publication_helper']['path']),
                              run_name='unchanged_original_publication_validators')
    originals = publisher['Inputs'](root)
    assert originals.document('strict-object-verification.json', group['original_master_sha256']) == master
    assert originals.document('source_pins.json', group['original_pins_sha256']) == pins
    checked = publisher['new_target'](originals, pins, master, MODULE)
    assert checked is not None and checked['selector'] == ['targets', MODULE]
    assert checked['axioms'] == actual['axioms'] == row['provenance']['axioms']
    assert actual['source_sha256'] == row['source_sha256'] and actual['object_sha256'] == row['object_sha256']
    assert set(master['cache_reconstruction']) == set(CACHE_MODULES)
    assert pins['cache_reconstruction_order'] == CACHE_MODULES
    for name in CACHE_MODULES:
        prior = base['modules'][name]
        cache = master['cache_reconstruction'][name]
        assert cache['source_sha256'] == prior['source_sha256']
        assert cache['actual_object_sha256'] == cache['expected_object_sha256'] == prior['object_sha256']
        assert cache['new_mathematical_result'] is False
        assert cache['fresh_official_replay'] is False and cache['repeated_official_replay'] is False
        for kind in ('source', 'object'):
            path = payload / prior[kind]
            assert path.is_file() and not path.is_symlink() and sha(path) == prior[kind + '_sha256']
            hardlink(path, root, 'payload/' + prior[kind])
        recovered = publisher['recovered_target'](originals, pins, master, name)
        assert recovered is not None and recovered['selector'] == ['cache_reconstruction', name]
    originals.unchanged()

    expected = dict(ctx['files'])
    assert target['source'] not in expected
    expected[target['source']] = {'sha256': target['source_sha256'], 'bytes': target['source_bytes']}
    assert expected == c['files'] and len(expected) == 673
    for name, pin in expected.items():
        path = payload / name
        assert path.is_file() and not path.is_symlink()
        assert pin.get('bytes') is None or path.stat().st_size == pin['bytes']
        assert sha(path) == pin['sha256']
    assert {path.relative_to(payload).as_posix() for path in (payload / 'lib').rglob('*.olean')} == {
        row['object'] for row in ctx['modules'].values()}
    def unchanged():
        base_unchanged()
        originals.unchanged()
        for path, (expected_sha, size) in watched.items():
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size == size and sha(path) == expected_sha
        assert sha(payload / row['source']) == row['source_sha256']
        assert sha(payload / row['object']) == row['object_sha256']
    unchanged()
    recovery = {'status': 'EXACT_246_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
        'base245_recovery': recovery245, 'accepted_context_sha256': digest(context_raw),
        'copied_original_pairs': 245, 'additional_module': MODULE,
        'additional_source_sha256': row['source_sha256'],
        'additional_object_sha256': row['object_sha256'],
        'original_master_sha256': group['original_master_sha256'],
        'original_target_sha256': group['original_target_sha256'],
        'original_master_status': master['status'],
        'original_dependency_compilation_true_preserved': True,
        'original_two_cache_reconstructions_preserved': CACHE_MODULES,
        'original_receipts_not_rebound': True,
        'old_dependency_compilations': 0, 'old_dependency_replays': 0,
        'original_publication_roundtrip_reused': True}
    (out / 'accepted246-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
