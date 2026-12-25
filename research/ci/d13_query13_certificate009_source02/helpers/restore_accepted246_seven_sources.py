#!/usr/bin/env python3
"""Copy-only246 pairs: unchanged245 restoration plus original accepted Alphabet; seven caller-staged sources."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, os, re, runpy

CONTEXT_SHA = 'f1ec690d4cdb8c67a8d22117e07a9c522f9bb3db67ecd67018eac6c4a7ce9cd1'
BASE245_SHA = '11d11a0d2f741b3e4bf31cd3b663e691a294b6c05e93ff2b31ea59eb17865316'
BASE_HELPER_SHA = '913e45698d0617681bb44adb0223f33fb682e1b23fafa7381a210004552e0617'
PUBLISHER_SHA = 'dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3'
OBJECT_LIMIT = 32 * 1024**2
LAST = 'P196.UniformSixRelaxationProbe.EvenEightSixteenLastInlet'
BINARY = 'P196.UniformSixRelaxationProbe.FiniteBinaryMaskProjection'
ALPHABET = 'P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Alphabet'
ADDED = {ALPHABET}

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
    base245_raw = public(c['base245_context'])
    assert digest(context_raw) == CONTEXT_SHA
    assert digest(base245_raw) == BASE245_SHA
    ctx, base245 = json.loads(context_raw), json.loads(base245_raw)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 246
    assert len(ctx['files']) == 672
    assert len(base245['modules']) == 245 and len(base245['files']) == 670
    assert set(ctx['modules']) == set(base245['modules']) | ADDED
    for module, row in base245['modules'].items():
        assert ctx['modules'][module] == row
    for name, pin in base245['files'].items():
        assert ctx['files'][name] == pin
    assert ctx['runtime'] == base245['runtime']
    assert ctx['runtime']['compiler_sha256'] == c['expected_compiler_sha256']
    assert ctx['runtime']['checker_sha256'] == c['expected_checker_sha256']
    assert ctx['runtime']['checker_commit'] == c['checker_source_commit']
    alphabet = ctx['modules'][ALPHABET]
    assert alphabet['new_compilation'] is False
    expected_accepted = dict(base245['files'])
    for kind in ('source', 'object'):
        assert alphabet[kind] not in expected_accepted
        pin = ctx['files'][alphabet[kind]]
        assert pin == {'sha256': alphabet[kind + '_sha256'], 'bytes': alphabet[kind + '_bytes']}
        expected_accepted[alphabet[kind]] = pin
    assert expected_accepted == ctx['files']

    # The unchanged245 helper stages the accepted Alphabet SOURCE followed
    # by seven caller-staged sources. Its restoration routine performs no proof action.
    # This delegated plan stages sources only; the outer controller owns its five new targets.
    assert len(c['target_order']) == 7 and len(set(c['target_order'])) == 7
    assert set(c['targets']) == set(c['target_order'])
    assert not set(c['targets']) & set(ctx['modules'])
    group = c['accepted_alphabet_group']
    assert json.loads(public(c['alphabet_group_pin'])) == group
    assert group['modules'] == [ALPHABET]
    assert group['original_dependency_count'] == 245
    assert group['original_master_status'] == 'failed'
    assert len(group['original_target_order']) == 32
    assert group['original_target_order'][0] == ALPHABET
    assert c['historical_remaining31_target_order'] == group['original_target_order'][1:]
    old_plan = copy.deepcopy(c)
    old_plan['accepted_context'] = c['base245_context']
    old_plan['verified_dependency_count'] = 245
    old_plan['modules'] = base245['modules']
    old_plan['restoration_helper'] = c['base245_restoration_helper']
    old_plan['publication_helper'] = c['base245_publication_helper']
    old_plan['target_order'] = [ALPHABET] + c['target_order']
    old_plan['targets'] = dict(c['targets'])
    alpha_binding = dict(c['accepted_alphabet_source_binding'])
    assert alpha_binding['source'] == alphabet['source']
    assert alpha_binding['object'] == alphabet['object']
    assert alpha_binding['source_sha256'] == alphabet['source_sha256']
    assert alpha_binding['source_bytes'] == alphabet['source_bytes']
    assert alpha_binding['imports'] == alphabet['imports']
    assert alpha_binding['public_source_path'] == group['pairs'][ALPHABET]['source']['path']
    old_plan['targets'][ALPHABET] = alpha_binding
    assert len(old_plan['target_order']) == len(old_plan['targets']) == 8
    old_plan['files'] = dict(base245['files'])
    for row in old_plan['targets'].values():
        assert row['source'] not in old_plan['files']
        old_plan['files'][row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert len(old_plan['files']) == 678
    old_helper_raw = public(c['base245_restoration_helper'])
    assert digest(old_helper_raw) == BASE_HELPER_SHA
    original = runpy.run_path(str(repo / c['base245_restoration_helper']['path']),
                              run_name='unchanged_original_accepted245_restore')
    payload, archive_path, recovery245, base_unchanged = original['restore'](
        old_plan, repo, out, download, sha)
    assert recovery245['status'] == 'EXACT_245_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'
    base_recovery = recovery245['base241_recovery']['base188_recovery']['base148_recovery']
    publisher_raw = public(c['publication_helper'])
    assert digest(publisher_raw) == PUBLISHER_SHA
    publisher = runpy.run_path(str(repo / c['publication_helper']['path']),
                              run_name='unchanged_accepted_target_validator')
    recovered, original_contexts, seen_groups = {}, [], set()
    assert len(c['accepted_after241_groups']) == 1
    for group in [c['accepted_alphabet_group']]:
        label = group['label']
        assert label not in seen_groups
        seen_groups.add(label)
        root = Path(group['original_output'])
        assert root.is_absolute() and root.parent == Path(os.environ['RUNNER_TEMP']).resolve()
        assert str(root).startswith('/home/runner/work/_temp/d13-')
        assert root not in {out, Path(base_recovery['original_paths_preserved_under'])}
        assert not root.exists() and not root.is_symlink()
        root.mkdir()
        raw_records = {}
        for member, pin in group['records'].items():
            data = public(pin)
            raw_records[member] = data
            put(root, member, data)
        master = json.loads(raw_records['strict-object-verification.json'])
        pins = json.loads(raw_records['source_pins.json'])
        for pin in group.get('evidence', []): public(pin)
        receipt_manifest = json.loads(raw_records['receipt_manifest.json'])
        assert receipt_manifest['status'] == master['status']
        assert receipt_manifest['source_commit'] == master['source_commit']
        assert receipt_manifest['completed_targets'] == master['completed_targets']
        for member, expected in receipt_manifest['sha256'].items():
            assert member in raw_records and digest(raw_records[member]) == expected
        assert digest(raw_records['strict-object-verification.json']) == group['master_sha256']
        assert digest(raw_records['source_pins.json']) == master['manifest_sha256']
        assert master['status'] == group['original_master_status']
        assert master['completed_targets'] == [ALPHABET]
        assert pins['target_order'] == group['original_target_order']
        assert master['source_commit'] == group['original_source_commit']
        assert master['modules'] == pins['modules']
        assert len(master['modules']) == group['original_dependency_count']
        assert master['compiler_sha256'] == c['expected_compiler_sha256']
        assert master['checker_sha256'] == c['expected_checker_sha256']
        assert master['checker_commit'] == c['checker_source_commit']
        assert master.get('LEAN_NUM_THREADS') == '1'
        for module, old in master['modules'].items():
            assert module in ctx['modules']
            assert pair_tuple(old) == pair_tuple(ctx['modules'][module])
        originals = publisher['Inputs'](root)
        assert originals.document('strict-object-verification.json', group['master_sha256']) == master
        assert originals.document('source_pins.json', master['manifest_sha256']) == pins
        assert group['modules'] and set(group['modules']) <= ADDED
        for module in group['modules']:
            assert module not in recovered
            row = ctx['modules'][module]
            actual = master['targets'][module]
            binding = pins['targets'][module]
            spec = group['pairs'][module]
            index = pins['target_order'].index(module)
            assert actual['status'] == 'passed' and actual['stage'] == 'complete'
            assert json.loads(raw_records['target-' + str(index) + '.json']) == actual
            assert row['provenance']['master_sha256'] == group['master_sha256']
            assert row['provenance']['target_sha256'] == digest(raw_records['target-' + str(index) + '.json'])
            assert row['provenance']['source_commit'] == group['original_source_commit']
            assert row['provenance']['receipt_commit'] == group['original_receipt_commit']
            assert row['provenance']['selector'] == ['targets', module]
            assert actual['source_sha256'] == binding['source_sha256'] == row['source_sha256']
            assert actual['object_sha256'] == row['object_sha256']
            assert binding['source'] == row['source'] and binding['object'] == row['object']
            assert binding['imports'] == row['imports']
            assert spec['object_sha256'] == row['object_sha256']
            assert spec['object_bytes'] == row['object_bytes']
            source = public(spec['source'])
            assert digest(source) == row['source_sha256'] and len(source) == row['source_bytes']
            assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode(), re.M) == row['imports']
            encoded = public(spec['encoded_object'])
            compressed = base64.b64decode(b''.join(encoded.split()), validate=True)
            if spec.get('gzip_sha256') is not None:
                assert digest(compressed) == spec['gzip_sha256']
                assert len(compressed) == spec['gzip_bytes']
            with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
                obj = stream.read(OBJECT_LIMIT + 1)
            assert 0 < len(obj) <= OBJECT_LIMIT
            assert len(obj) == row['object_bytes'] and digest(obj) == row['object_sha256']
            src = payload / row['source']
            if src.exists():
                assert module in ADDED  # exact accepted source staged by unchanged241 helper
                assert src.is_file() and not src.is_symlink()
                assert src.read_bytes() == source
            else:
                put(payload, row['source'], source)
            object_path = put(payload, row['object'], obj)
            hardlink(src, root, 'payload/' + row['source'])
            hardlink(object_path, root, 'payload/' + row['object'])
            assert actual['source'] == str(root / 'payload' / row['source'])
            assert actual['object'] == str(root / 'payload' / row['object'])
            for key, prefix in [('build', 'strict-build-'), ('replay', 'official-same-object-replay-'),
                                ('endpoint_audit', 'audit-imported-endpoints-')]:
                action = actual[key]
                assert json.loads(raw_records[prefix + str(index) + '.json']) == action
                assert action in master['actions']
                assert action['exit_code'] == 0 and action['status'] == 'passed'
                assert action['wall_timeout'] is False
                assert action['cpu_limit_seconds'] == 1200 and action['wall_limit_seconds'] == 1210
                assert action['address_space_limit_bytes'] == 8 * 1024**3
                assert action['LEAN_NUM_THREADS'] == '1' and len(action['cpu_affinity']) == 1
                assert action['cwd'] == str(root / 'payload/sources')
                assert action['LEAN_PATH'] == str(root / 'payload/lib')
                assert action['log'] == str(root / (prefix + str(index) + '.log'))
                if key == 'build':
                    expected = [master['compiler'], '-j1', '-DwarningAsError=true',
                                '-o', actual['object'], actual['source']]
                elif key == 'replay':
                    expected = [master['checker'], module]
                else:
                    expected = [master['compiler'], '-j1', '-DwarningAsError=true',
                                str(root / ('AuditTarget' + str(index) + '.lean'))]
                assert action['command'] == expected
            checked = publisher['new_target'](originals, pins, master, module)
            assert checked is not None
            assert checked['axioms'] == actual['axioms'] == row['provenance']['axioms']
            assert checked['selector'] == ['targets', module]
            recovered[module] = {
                'source_sha256': row['source_sha256'], 'object_sha256': row['object_sha256'],
                'object_bytes': row['object_bytes'], 'master_sha256': group['master_sha256'],
                'target_sha256': row['provenance']['target_sha256'],
                'original_master_status': master['status'], 'original_output': str(root),
                'selected_raw_target_and_actions_unchanged': True,
                'source_object_same_as_original_accepted_bytes': True,
                'old_compiler_calls': 0, 'old_replay_calls': 0,
            }
        originals.unchanged()
        original_contexts.append(originals)
    assert set(recovered) == ADDED
    # All seven caller-staged sources were staged by the source-count-adapted245 helper.
    expected_files = dict(ctx['files'])
    for module in c['target_order']:
        row = c['targets'][module]
        assert row['source'] not in expected_files
        expected_files[row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert expected_files == c['files'] and len(expected_files) == 679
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
        for original_input in original_contexts:
            original_input.unchanged()
        for path, (expected, size) in watched.items():
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size == size and sha(path) == expected
        for module in ADDED:
            row = ctx['modules'][module]
            assert sha(payload / row['source']) == row['source_sha256']
            assert sha(payload / row['object']) == row['object_sha256']
    unchanged()
    recovery = {
        'status': 'EXACT_246_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
        'base245_recovery': recovery245,
        'accepted_context_sha256': digest(context_raw),
        'base245_context_sha256': digest(base245_raw),
        'copied_original_pairs': 245, 'copied_additional_accepted_pairs': recovered,
        'old_module_records_preserved': True, 'original_receipts_not_rebound': True,
        'dependency_compilations': 0, 'dependency_replays': 0,
        'historical_native_attempts_preserved': c['interrupted_native_attempts'],
    }
    (out / 'accepted246-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
