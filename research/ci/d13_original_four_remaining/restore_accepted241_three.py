#!/usr/bin/env python3
"""Copy-only 241-pair union; original accepted188 restoration is delegated unchanged."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, re, runpy, tarfile

CONTEXT_SHA = 'aa93b8db56438cfad8a0fe3d146ddfe772a4e07deabdb1929cbe152b0fc17819'
BASE_CONTEXT_SHA = 'ed63cfb7131144b7257a8b79f6dc488b2318de2159e7a0fb43d5ecdb9ba32db0'
BASE_HELPER_SHA = 'c02fe0e84083d083869e74d64f0666931e053330cdecbc08898ba773cd848233'
MATERIALS_SHA = '2ceddcb1ae3911202f279dca8c35613bf3b54b4c8b7858a33fe4d93c2f94bf72'
FILE_LIMIT = 32 * 1024**2
ARCHIVE_LIMIT = 64 * 1024**2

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
        assert 0 <= len(data) <= FILE_LIMIT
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
    def inflate(data, expected):
        assert 0 < expected <= ARCHIVE_LIMIT
        with gzip.GzipFile(fileobj=io.BytesIO(data), mode='rb') as stream:
            result = stream.read(expected + 1)
        assert len(result) == expected
        return result

    context_raw = public(c['accepted_context'])
    base_raw = public(c['base188_context'])
    assert digest(context_raw) == CONTEXT_SHA
    assert digest(base_raw) == BASE_CONTEXT_SHA
    ctx, base_ctx = json.loads(context_raw), json.loads(base_raw)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 241
    assert len(ctx['files']) == 662
    assert len(base_ctx['modules']) == 188 and len(base_ctx['files']) == 556
    assert ctx['runtime']['compiler_sha256'] == c['expected_compiler_sha256']
    assert ctx['runtime']['checker_sha256'] == c['expected_checker_sha256']
    assert ctx['runtime']['checker_commit'] == c['checker_source_commit']
    for module, row in base_ctx['modules'].items():
        assert ctx['modules'][module] == row
    for name, pin in base_ctx['files'].items():
        assert ctx['files'][name] == pin

    materials_raw = public(c['old53_materials'])
    assert digest(materials_raw) == MATERIALS_SHA
    materials = json.loads(materials_raw)
    assert materials['schema'] == 'p196.copy_only_old53.materials.v1'
    assert materials['selected_context']['sha256'] == CONTEXT_SHA
    assert materials['base_context']['sha256'] == BASE_CONTEXT_SHA
    assert (materials['selected_count'], materials['base_count'],
            materials['addition_count'], materials['accepted_files']) == (241, 188, 53, 662)
    additions = set(ctx['modules']) - set(base_ctx['modules'])
    assert len(additions) == 53 and set(materials['pairs']) == additions
    expected_old_files = dict(base_ctx['files'])
    for module, spec in materials['pairs'].items():
        row = spec['row']
        assert row == ctx['modules'][module]
        assert row['new_compilation'] is False
        assert 0 < row['source_bytes'] <= FILE_LIMIT and 0 < row['object_bytes'] <= FILE_LIMIT
        for kind in ('source', 'object'):
            assert row[kind] not in expected_old_files
            pin = ctx['files'][row[kind]]
            assert pin['sha256'] == row[kind + '_sha256']
            assert pin.get('bytes') in (None, row[kind + '_bytes'])
            expected_old_files[row[kind]] = pin
    assert expected_old_files == ctx['files']

    # The reviewed original raw records remain byte-bound, including failed masters
    # with accepted selected targets and explicitly qualified historical receipts.
    assert len(materials['metadata_files']) == 310
    for pin in materials['metadata_files']:
        public(pin)
    documents = {name: json.loads(public(pin))
                 for name, pin in materials['required_metadata'].items()}
    t6, t47 = documents['transport6'], documents['transport47']
    original_rows = dict(t6['pairs'])
    assert len(original_rows) == 6
    assert not set(original_rows) & set(t47['rank']['modules'])
    original_rows.update(t47['rank']['modules'])
    assert len(t47['rank']['modules']) == 46
    physical = t47['physical_three_tail']['module']
    physical_name = physical['source'][len('sources/'):-len('.lean')].replace('/', '.')
    assert physical_name not in original_rows
    original_rows[physical_name] = physical
    assert set(original_rows) == additions
    for module, row in original_rows.items():
        assert row == ctx['modules'][module]
    assert t6['new_object_downloads'] == t6['new_object_decodes'] == t6['new_proof_executions'] == 0
    assert t47['compiler_calls'] == t47['checker_calls'] == t47['old_object_downloads'] == t47['old_object_decodes'] == 0

    # The original helper has a three-source staging cardinality. It stages the
    # first three new sources only; all five are independently checked below.
    assert len(c['target_order']) == 3 and len(set(c['target_order'])) == 3
    assert set(c['targets']) == set(c['target_order'])
    assert not set(c['target_order']) & set(ctx['modules'])
    base = copy.deepcopy(c)
    base['accepted_context'] = c['base188_context']
    base['modules'] = base_ctx['modules']
    base['target_order'] = c['target_order'][:3]
    base['targets'] = {module: c['targets'][module] for module in base['target_order']}
    base['files'] = dict(base_ctx['files'])
    for row in base['targets'].values():
        assert row['source'] not in base['files']
        base['files'][row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert len(base['files']) == 559
    helper_raw = public(c['base188_restoration_helper'])
    assert digest(helper_raw) == BASE_HELPER_SHA
    old = runpy.run_path(str(repo / c['base188_restoration_helper']['path']),
                        run_name='unchanged_original_accepted188_restore')
    payload, archive_path, base_recovery, base_unchanged = old['restore'](
        base, repo, out, download, sha)
    assert base_recovery['status'] == 'EXACT_188_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'

    # These two objects have a permanent split archive, rather than new encodings.
    # Inspect every member safely, but select only the two already accepted objects.
    archive = materials['archive']
    part_manifest = json.loads(public(archive['manifest']))
    assert part_manifest['archive_bytes'] == archive['bytes'] == 18120827
    assert part_manifest['archive_sha256'] == archive['sha256']
    assert len(part_manifest['parts']) == len(archive['parts']) == 35
    chunks = []
    for original, pin in zip(part_manifest['parts'], archive['parts']):
        assert (original['git_blob_sha'], original['sha256'], original['bytes']) == (
            pin['blob'], pin['sha256'], pin['bytes'])
        chunks.append(public(pin))
    compressed = b''.join(chunks)
    assert len(compressed) == archive['bytes'] and digest(compressed) == archive['sha256']
    assert archive['max_tar_bytes'] == ARCHIVE_LIMIT
    with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
        tar_raw = stream.read(ARCHIVE_LIMIT + 1)
    assert 0 < len(tar_raw) <= ARCHIVE_LIMIT
    selected = {}
    needed = set(archive['selected_members'])
    assert needed == {spec['transport']['member'] for spec in materials['pairs'].values()
                      if spec['transport']['kind'] == 'EXISTING_PERMANENT_ARCHIVE_PARTS'}
    assert len(needed) == 2
    with tarfile.open(fileobj=io.BytesIO(tar_raw), mode='r:') as tar:
        members = tar.getmembers()
        assert len(members) <= 512
        seen, regular_count, regular_bytes = set(), 0, 0
        for member in members:
            name = member.name[2:] if member.name.startswith('./') else member.name
            if name in ('', '.'):
                assert member.isdir()
                continue
            safe(name)
            assert name not in seen
            seen.add(name)
            assert member.isfile() or member.isdir()
            assert not member.issym() and not member.islnk()
            if member.isfile():
                assert 0 <= member.size <= FILE_LIMIT
                regular_count += 1
                regular_bytes += member.size
            if name in needed:
                assert member.isfile()
                stream = tar.extractfile(member)
                assert stream is not None
                data = stream.read(member.size + 1)
                assert len(data) == member.size
                selected[name] = data
        assert regular_count == archive['expected_regular_files'] == 256
        assert regular_bytes == archive['expected_uncompressed_file_bytes'] == 56605470
    assert set(selected) == needed

    recovered = {}
    for module in sorted(additions):
        spec = materials['pairs'][module]
        row = ctx['modules'][module]
        source = public(spec['source'])
        assert (digest(source), len(source)) == (row['source_sha256'], row['source_bytes'])
        assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',
                          source.decode('utf-8'), re.M) == row['imports']
        transport = spec['transport']
        if transport['kind'] == 'RAW_GIT_BLOB':
            obj = public(transport['file'])
        elif transport['kind'] == 'GZIP_BASE64_GIT_BLOB':
            encoded = public(transport['file'])
            compressed_object = base64.b64decode(b''.join(encoded.split()), validate=True)
            obj = inflate(compressed_object, row['object_bytes'])
        else:
            assert transport['kind'] == 'EXISTING_PERMANENT_ARCHIVE_PARTS'
            obj = selected[transport['member']]
        assert (digest(obj), len(obj)) == (row['object_sha256'], row['object_bytes'])
        put(payload, row['source'], source)
        put(payload, row['object'], obj)
        recovered[module] = {
            'source_sha256': row['source_sha256'], 'object_sha256': row['object_sha256'],
            'source_bytes': row['source_bytes'], 'object_bytes': row['object_bytes'],
            'original_provenance': row['provenance'], 'original_status': row['status'],
            'transport_kind': transport['kind'],
            'source_object_equal_original_accepted_bytes': True,
            'dependency_compilations': 0, 'dependency_replays': 0,
        }

    for module in c['target_order'][3:]:
        row = c['targets'][module]
        source = public({'path': row['public_source_path'], 'sha256': row['source_sha256'],
                         'bytes': row['source_bytes']})
        put(payload, row['source'], source)
    expected_files = dict(ctx['files'])
    for module in c['target_order']:
        row = c['targets'][module]
        assert row['source'] not in expected_files
        expected_files[row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert expected_files == c['files'] and len(expected_files) == 665
    for name, pin in expected_files.items():
        path = payload / name
        assert path.is_file() and not path.is_symlink()
        assert pin.get('bytes') is None or path.stat().st_size == pin['bytes']
        assert sha(path) == pin['sha256']
    expected_objects = {row['object'] for row in ctx['modules'].values()}
    actual_objects = {path.relative_to(payload).as_posix()
                      for path in (payload / 'lib').rglob('*.olean')}
    assert expected_objects == actual_objects

    def unchanged():
        base_unchanged()
        for path, (expected, size) in watched.items():
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size == size and sha(path) == expected
        for module in additions:
            row = ctx['modules'][module]
            assert sha(payload / row['source']) == row['source_sha256']
            assert sha(payload / row['object']) == row['object_sha256']
    unchanged()
    recovery = {
        'status': 'EXACT_241_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
        'base188_recovery': base_recovery,
        'accepted_context_sha256': digest(context_raw),
        'base_context_sha256': digest(base_raw),
        'old53_materials_sha256': digest(materials_raw),
        'copied_original_pairs': 188, 'copied_additional_accepted_pairs': recovered,
        'old_module_records_preserved': True, 'original_receipts_not_rebound': True,
        'original_qualification_records': materials['qualifications'],
        'dependency_compilations': 0, 'dependency_replays': 0,
        'historical_native_attempts_preserved': c['interrupted_native_attempts'],
    }
    (out / 'accepted241-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
