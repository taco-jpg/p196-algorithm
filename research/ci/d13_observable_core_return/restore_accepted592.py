#!/usr/bin/env python3
"""Copy-only592 pairs: unchanged516 restoration plus76 original accepted outputs; one observable-core target."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, os, re, runpy

CONTEXT_SHA = '0bebed395b233ced0249ff40e315e2db32f0bfa5b9a75de178df9c42e59daccd'
BASE516_SHA = '2e94c9d5eecf0ca9e805aea9b5d1774d045accb16df532b99466cbc81bff3ae1'
BASE_HELPER_SHA = 'd1bcebae6e8187542f20c0eac35bf3a76624ba68813d6232561c3f72541c81d8'
PUBLISHER_SHA = 'bbc69e609a9b98519cda5af1b029ab442c354934fc5405326d55a2ffef72c7f2'
OBJECT_LIMIT = 32 * 1024**2
LAST = 'P196.UniformSixRelaxationProbe.EvenEightSixteenLastInlet'
BINARY = 'P196.UniformSixRelaxationProbe.FiniteBinaryMaskProjection'
ADDED = set(["P196.UniformSixRelaxationProbe.FiniteSavedCoreIndexAlignment","P196.UniformSixRelaxationProbe.First228FourHistoryEntry","P196.UniformSixRelaxationProbe.First228NormalizedLocalFilters","P196.UniformSixRelaxationProbe.First228OriginalSavedFiveEntry","P196.UniformSixRelaxationProbe.First228OriginalSavedSixEntry","P196.UniformSixRelaxationProbe.First228OriginalSavedSixInterior","P196.UniformSixRelaxationProbe.First228OriginalSavedSixPath","P196.UniformSixRelaxationProbe.First228OriginalSavedSixPathShapes","P196.UniformSixRelaxationProbe.NormalizedSavedSixPorts","P196.UniformSixRelaxationProbe.NormalizedSixSupport","P196.UniformSixRelaxationProbe.OriginalSavedSixInheritedCutWitness","P196.UniformSixRelaxationProbe.OriginalSavedSixNegativeSupport","P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate","P196.UniformSixRelaxationProbe.SavedFourSeedLift","P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C000","P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C001","P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C002","P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C003","P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C004","P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C005","P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C006","P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C007","P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C008","P196.UniformSixRelaxationProbe.SavedFourSeedLiftChunks.C009","P196.UniformSixRelaxationProbe.SavedFourSeedLiftData","P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block00","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block01","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block02","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block03","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block04","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block05","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block06","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block07","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block08","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block09","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block10","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block11","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block12","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block13","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block14","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block15","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block16","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block17","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block18","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block19","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block20","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block21","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block22","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block23","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block24","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block25","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block26","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block27","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block28","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block29","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block30","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block31","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block32","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block33","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block34","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block35","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block36","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block37","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block38","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block39","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block40","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block41","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block42","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block43","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block44","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block45","P196.UniformSixRelaxationProbe.SavedSixSuccessorCoverage","P196.UniformSixRelaxationProbe.SavedSixSuccessorFromFilters","P196.UniformSixRelaxationProbe.SavedSixSuccessorTables"])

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
    base516_raw = public(c['base516_context'])
    assert digest(context_raw) == CONTEXT_SHA
    assert digest(base516_raw) == BASE516_SHA
    ctx, base516 = json.loads(context_raw), json.loads(base516_raw)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 592
    assert len(ctx['files']) == 1364
    assert len(base516['modules']) == 516 and len(base516['files']) == 1212
    assert set(ctx['modules']) == set(base516['modules']) | ADDED
    for prior in (base516,):
        for module, row in prior['modules'].items():
            assert ctx['modules'][module] == row
        for name, pin in prior['files'].items():
            assert ctx['files'][name] == pin
    assert ctx['runtime']['compiler_sha256'] == c['expected_compiler_sha256']
    assert ctx['runtime']['checker_sha256'] == c['expected_checker_sha256']
    assert ctx['runtime']['checker_commit'] == c['checker_source_commit']
    expected_accepted = dict(base516['files'])
    for module in ADDED:
        row = ctx['modules'][module]
        assert row['new_compilation'] is False
        for kind in ('source', 'object'):
            assert row[kind] not in expected_accepted
            pin = ctx['files'][row[kind]]
            assert pin['sha256'] == row[kind + '_sha256']
            assert pin.get('bytes') in (None, row[kind + '_bytes'])
            expected_accepted[row[kind]] = pin
    assert expected_accepted == ctx['files']

    # Delegate only source staging for the original accepted FourCertificate target.
    # Their proofs are never invoked; the same original objects are copied below.
    assert len(c['target_order']) == 1 and len(set(c['target_order'])) == 1
    assert set(c['targets']) == set(c['target_order'])
    assert not set(c['targets']) & set(ctx['modules'])
    assert len(c['accepted_after516_groups']) == 21
    selected = c['accepted_after516_groups'][0]
    assert selected['modules'] == [
        "P196.UniformSixRelaxationProbe.SavedFourHistoryCertificate"
    ]
    old_plan = copy.deepcopy(c)
    old_plan['accepted_context'] = c['base516_context']
    old_plan['verified_dependency_count'] = 516
    old_plan['modules'] = base516['modules']
    old_plan['target_order'] = list(selected['modules'])
    old_plan['targets'] = {}
    old_plan['files'] = dict(base516['files'])
    for module in old_plan['target_order']:
        row = ctx['modules'][module]
        source_pin = selected['pairs'][module]['source']
        assert (source_pin['sha256'], source_pin['bytes']) == (
            row['source_sha256'], row['source_bytes'])
        old_plan['targets'][module] = {
            'source': row['source'], 'object': row['object'],
            'source_sha256': row['source_sha256'], 'source_bytes': row['source_bytes'],
            'imports': row['imports'], 'public_source_path': source_pin['path']}
        assert row['source'] not in old_plan['files']
        old_plan['files'][row['source']] = {
            'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert len(old_plan['target_order']) == len(old_plan['targets']) == 1
    assert len(old_plan['files']) == 1213
    old_helper_raw = public(c['base516_restoration_helper'])
    assert digest(old_helper_raw) == BASE_HELPER_SHA
    original = runpy.run_path(str(repo / c['base516_restoration_helper']['path']),
                              run_name='unchanged_accepted516_original_source_staging_only')
    payload, archive_path, recovery516, base_unchanged = original['restore'](
        old_plan, repo, out, download, sha)
    assert recovery516['status'] == 'EXACT_516_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'
    base_recovery = recovery516['base478_recovery']['base477_recovery']['base253_recovery']['base251_recovery']['base250_recovery']['base245_recovery']['base241_recovery']['base188_recovery']['base148_recovery']
    publisher_raw = public(c['publication_helper'])
    assert digest(publisher_raw) == PUBLISHER_SHA
    publisher = runpy.run_path(str(repo / c['publication_helper']['path']),
                              run_name='unchanged_accepted_target_validator')
    recovered, original_contexts, seen_groups = {}, [], set()
    assert len(c['accepted_after516_groups']) == 21
    for group in c['accepted_after516_groups']:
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
                assert module in ADDED  # exact accepted source staged by unchanged251 helper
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
    for module in c['target_order']:
        row = c['targets'][module]
        source = public({'path': row['public_source_path'],
                         'sha256': row['source_sha256'], 'bytes': row['source_bytes']})
        assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode(), re.M) == row['imports']
        put(payload, row['source'], source)
    expected_files = dict(ctx['files'])
    for module in c['target_order']:
        row = c['targets'][module]
        assert row['source'] not in expected_files
        expected_files[row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert expected_files == c['files'] and len(expected_files) == 1365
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
        'status': 'EXACT_592_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
        'base516_recovery': recovery516,
        'accepted_context_sha256': digest(context_raw),
        'base516_context_sha256': digest(base516_raw),
        'copied_original_pairs': 516, 'copied_additional_accepted_pairs': recovered,
        'old_module_records_preserved': True, 'original_receipts_not_rebound': True,
        'dependency_compilations': 0, 'dependency_replays': 0,
        'historical_native_attempts_preserved': c['interrupted_native_attempts'],
    }
    (out / 'accepted592-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
