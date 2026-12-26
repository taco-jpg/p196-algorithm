#!/usr/bin/env python3
"""Copy634 accepted pairs: unchanged545 staging, six original cohorts, preserved Certificate only."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, os, re, runpy

CONTEXT_SHA = '36d777531023a43f1eaaf007b6d66a9720f92503dd51462c8510aeacff514170'
BASE545_SHA = 'f46fef81be3ba17e7a4ee197140389c3bd1fa3594f72987b611a2019c3f9c28c'
BASE_HELPER_SHA = '39cfd3f88c8639146320c4c4fe3794f7d3d2d1dd73fc8c41cf132c962424690b'
PUBLISHER_SHA = 'dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3'
OBJECT_LIMIT = 32 * 1024**2
LAST = 'P196.UniformSixRelaxationProbe.EvenEightSixteenLastInlet'
BINARY = 'P196.UniformSixRelaxationProbe.FiniteBinaryMaskProjection'
ADDED_ORDER = ['P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block001', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block002', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block003', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block004', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block005', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block006', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block007', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block008', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block009', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block010', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block011', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block012', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block013', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block014', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block015', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block016', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block017', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block018', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block019', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block020', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block021', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block022', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block023', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block024', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block025', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block026', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block027', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block028', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block029', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block030', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block031', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block032', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block033', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block034', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block035', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block036', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block037', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block038', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block039', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block040', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block041', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block042', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block043', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block044', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block045', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block046', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block047', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block048', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block049', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block050', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block051', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block052', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block053', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block054', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block055', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block056', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block057', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block058', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block059', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block060', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block061', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block062', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block063', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block064', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block065', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block066', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block067', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block068', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block069', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block070', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block071', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block072', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block073', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block074', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block075', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block076', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block077', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block078', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block079', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block080', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block081', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block082', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block083', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block084', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block085', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block086', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block087', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block088', 'P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Blocks.Block089']
ADDED = set(ADDED_ORDER)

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
    base545_raw = public(c['base545_context'])
    assert digest(context_raw) == CONTEXT_SHA
    assert digest(base545_raw) == BASE545_SHA
    ctx, base545 = json.loads(context_raw), json.loads(base545_raw)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 634
    assert len(ctx['files']) == 1448
    assert len(base545['modules']) == 545 and len(base545['files']) == 1270
    assert set(ctx['modules']) == set(base545['modules']) | ADDED
    for module, row in base545['modules'].items():
        assert ctx['modules'][module] == row
    for name, pin in base545['files'].items():
        assert ctx['files'][name] == pin
    assert ctx['runtime'] == base545['runtime']
    assert ctx['runtime']['compiler_sha256'] == c['expected_compiler_sha256']
    assert ctx['runtime']['checker_sha256'] == c['expected_checker_sha256']
    assert ctx['runtime']['checker_commit'] == c['checker_source_commit']
    expected_accepted = dict(base545['files'])
    for module in ADDED_ORDER:
        row = ctx['modules'][module]
        assert row['new_compilation'] is False
        for kind in ('source', 'object'):
            assert row[kind] not in expected_accepted
            pin = ctx['files'][row[kind]]
            assert pin == {'sha256': row[kind + '_sha256'], 'bytes': row[kind + '_bytes']}
            expected_accepted[row[kind]] = pin
    assert expected_accepted == ctx['files']

    # The unchanged copy545 delegate receives a separately pinned source-staging caller.
    # Its sole new source is staged before the 89 accepted block objects are copied.
    assert 1 <= len(c['target_order']) <= 17
    assert set(c['targets']) == set(c['target_order'])
    assert not set(c['targets']) & set(ctx['modules'])
    copy_plan = json.loads(public(c['copy_plan']))
    assert copy_plan['accepted_context']['sha256'] == CONTEXT_SHA
    assert copy_plan['base_context']['sha256'] == BASE545_SHA
    assert copy_plan['added_order'] == ADDED_ORDER
    assert c['target_order'] == copy_plan['cohorts'][c['lane']]['target_order']
    groups = copy_plan['groups']
    assert len(groups) == 6
    assert [module for entry in groups for module in entry['group']['modules']] == ADDED_ORDER
    for entry in groups:
        group = entry['group']
        assert json.loads(public(entry['group_pin'])) == group
        assert group['original_dependency_count'] == 545
        assert group['original_master_status'] == 'passed'
    staging_raw = public(c['base545_staging_caller'])
    assert c['base545_staging_caller'] == copy_plan['base545_staging_caller']
    old_plan = json.loads(staging_raw)
    assert old_plan['status'] == 'COPY_ONLY_STAGING_PLAN_NOT_NATIVE_RUNNABLE'
    assert old_plan['accepted_context'] == c['base545_context']
    assert old_plan['modules'] == base545['modules']
    assert old_plan['restoration_helper'] == c['base545_restoration_helper'] == copy_plan['base545_helper']
    assert old_plan['verified_dependency_count'] == 545
    assert old_plan['copy_plan'] == copy_plan['staging_plan']
    assert old_plan['target_order'] == c['target_order'] and len(c['target_order']) == 1
    assert old_plan['targets'] == c['targets']
    staged_files = dict(base545['files'])
    for module in c['target_order']:
        row = c['targets'][module]
        staged_files[row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert old_plan['files'] == staged_files
    for name, pin in old_plan['public_files'].items():
        assert c['public_files'][name] == pin
    old_helper_raw = public(c['base545_restoration_helper'])
    assert digest(old_helper_raw) == BASE_HELPER_SHA
    original = runpy.run_path(str(repo / c['base545_restoration_helper']['path']),
                              run_name='unchanged_accepted545_certificate_source_staging')
    payload, archive_path, recovery545, base_unchanged = original['restore'](
        old_plan, repo, out, download, sha)
    assert recovery545['status'] == 'EXACT_545_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'
    base_recovery = recovery545['base541_recovery']['base538_recovery']['base534_recovery']['base296_recovery']['base279_recovery']['base278_recovery']['base261_recovery']['base248_recovery']['base246_recovery']['base245_recovery']['base241_recovery']['base188_recovery']['base148_recovery']
    publisher_raw = public(c['publication_helper'])
    assert digest(publisher_raw) == PUBLISHER_SHA
    publisher = runpy.run_path(str(repo / c['publication_helper']['path']),
                              run_name='unchanged_accepted_target_validator')
    recovered, original_contexts, seen_groups = {}, [], set()
    assert len(c['accepted_after241_groups']) == 1
    for entry in groups:
        group = entry['group']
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
        assert master['completed_targets'] == group['modules']
        assert pins['target_order'] == group['modules']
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
                assert module in ADDED  # exact original accepted source identity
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
    # Stage only the current bounded missing-proof cohort after all original copies.
    for module in c['target_order']:
        row = c['targets'][module]
        source = public({'path': row['public_source_path'], 'sha256': row['source_sha256'], 'bytes': row['source_bytes']})
        assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode(), re.M) == row['imports']
        staged = payload / row['source']
        assert staged.is_file() and not staged.is_symlink()
        assert staged.read_bytes() == source
        assert not (payload / row['object']).exists()
    expected_files = dict(ctx['files'])
    for module in c['target_order']:
        row = c['targets'][module]
        assert row['source'] not in expected_files
        expected_files[row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert expected_files == c['files'] and len(expected_files) == 1448 + len(c['target_order'])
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
        'status': 'EXACT_634_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
        'base545_recovery': recovery545,
        'accepted_context_sha256': digest(context_raw),
        'base545_context_sha256': digest(base545_raw),
        'copied_original_pairs': 545, 'copied_additional_accepted_pairs': recovered,
        'old_module_records_preserved': True, 'original_receipts_not_rebound': True,
        'dependency_compilations': 0, 'dependency_replays': 0,
        'historical_native_attempts_preserved': c['interrupted_native_attempts'],
    }
    (out / 'accepted634-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
