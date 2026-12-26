#!/usr/bin/env python3
"""Copy550 prospective accepted pairs: exact547 delegate plus three original accepted outputs.
Preparation is inert until the actual W12 SOURCE02 acceptance is bound.
"""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, os, re, runpy

CONTEXT_SHA = '2b9687c295745107d721d1d995d78a2152a27dc483852bafbcf203f8aeb22ba7'
KNOWN549_SHA = '3efa2cf08c40c9e19952549ee19543b93f6187fe1e13fc872515e1a329dc9c79'
ORIGINAL326_SHA = '9915d36cb183b17e5e79cad1f194476cc0b884b0110dddf548c9582c53bad4fa'
BASE547_SHA = '97f6124fe4d87e25c16bed9ed8d69ade606916b4d9fde1843375bebcb5ad96e5'
BASE_HELPER_SHA = '5145692666b84fc4b06363930dea7223f1e98ad01bf93e2fb16d4bc4bc61cc0a'
CORE_MODULE = 'P196.UniformSixRelaxationProbe.Query20W12ObservedInlets'
CORE_SOURCE_SHA = '57b794e50051a36c24aabe0a07f1cb698d5975d676a2a53a090bbd85b4838331'
PUBLISHER_SHA = 'dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3'
OBJECT_LIMIT = 32 * 1024**2
ADDED_ORDER = ["P196.UniformSixRelaxationProbe.EvenEightEightSeventeenTurn","P196.UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn","P196.UniformSixRelaxationProbe.Query20W12ObservedInlets"]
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

    assert c['w12_core_acceptance'] is not None, 'Actual W12 SOURCE02 acceptance is still unbound'
    context_raw = public(c['accepted_context'])
    base547_raw = public(c['base547_context'])
    known549_raw = public(c['known549_context'])
    original326_raw = public(c['original326_context'])
    assert digest(context_raw) == CONTEXT_SHA
    assert digest(base547_raw) == BASE547_SHA
    assert digest(known549_raw) == KNOWN549_SHA
    assert digest(original326_raw) == ORIGINAL326_SHA
    ctx, base547 = json.loads(context_raw), json.loads(base547_raw)
    known549, original326 = json.loads(known549_raw), json.loads(original326_raw)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 550
    assert len(ctx['files']) == 1280
    assert len(base547['modules']) == 547 and len(base547['files']) == 1274
    assert len(known549['modules']) == 549 and len(known549['files']) == 1278
    assert len(original326['modules']) == 326
    assert set(ctx['modules']) == set(base547['modules']) | ADDED
    assert set(known549['modules']) == set(base547['modules']) | set(ADDED_ORDER[:2])
    for prior in (base547, known549):
        for module, row in prior['modules'].items():
            assert ctx['modules'][module] == row
        for name, pin in prior['files'].items():
            assert ctx['files'][name] == pin
        assert ctx['runtime'] == prior['runtime']
    for key in ('compiler_sha256', 'checker_sha256', 'checker_commit'):
        assert original326['runtime'][key] == ctx['runtime'][key]
    assert ctx['runtime']['compiler_sha256'] == c['expected_compiler_sha256']
    assert ctx['runtime']['checker_sha256'] == c['expected_checker_sha256']
    assert ctx['runtime']['checker_commit'] == c['checker_source_commit']
    core = c['w12_core_acceptance']
    assert core['module'] == CORE_MODULE and core['entry'] == ctx['modules'][CORE_MODULE]
    assert core['entry']['source_sha256'] == CORE_SOURCE_SHA
    assert core['entry']['source_bytes'] == 433628
    assert len(core['entry']['provenance']['axioms']) == 5
    expected_accepted = dict(base547['files'])
    for module in ADDED_ORDER:
        row = ctx['modules'][module]
        assert row['new_compilation'] is False
        for kind in ('source', 'object'):
            assert row[kind] not in expected_accepted
            pin = ctx['files'][row[kind]]
            assert pin == {'sha256': row[kind + '_sha256'], 'bytes': row[kind + '_bytes']}
            expected_accepted[row[kind]] = pin
    assert expected_accepted == ctx['files']

    # Delegate the unchanged four-source caller on its actual547 basis.
    # All four staged source slots remain unaccepted and are removed after copying.
    assert len(c['target_order']) == 3
    assert set(c['targets']) == set(c['target_order'])
    assert not set(c['targets']) & set(ctx['modules'])
    copy_plan = json.loads(public(c['copy_plan']))
    assert copy_plan['status'] == 'ACTUAL_W12_CORE_BOUND_PREPARED'
    assert copy_plan['accepted_context']['sha256'] == CONTEXT_SHA
    assert copy_plan['base_context547']['sha256'] == BASE547_SHA
    assert copy_plan['known_context549']['sha256'] == KNOWN549_SHA
    assert copy_plan['original_context326']['sha256'] == ORIGINAL326_SHA
    assert copy_plan['added_order'] == ADDED_ORDER
    assert copy_plan['core_acceptance'] == core
    assert c['target_order'] == copy_plan['cohorts'][c['lane']]['target_order']
    groups = copy_plan['groups']
    assert len(groups) == 3 and all(entry is not None for entry in groups)
    assert [list(entry['group']['modules']) for entry in groups] == [[module] for module in ADDED_ORDER]
    for entry in groups:
        group = entry['group']
        assert json.loads(public(entry['group_pin'])) == group
        assert group['original_master_status'] == 'passed'
    assert groups[2]['group_pin'] == core['group_pin']
    original_caller_raw = public(c['base547_original_caller'])
    assert c['base547_original_caller'] == copy_plan['base547_caller']
    old_plan = json.loads(original_caller_raw)
    assert old_plan['accepted_context'] == c['base547_context']
    assert old_plan['modules'] == base547['modules']
    assert old_plan['restoration_helper'] == c['base547_restoration_helper'] == copy_plan['base547_helper']
    assert old_plan['verified_dependency_count'] == 547
    assert old_plan['target_order'] == copy_plan['base547_staged_target_order']
    assert len(old_plan['target_order']) == len(old_plan['targets']) == 4
    assert not set(old_plan['targets']) & set(ctx['modules'])
    for name, pin in old_plan['public_files'].items():
        assert c['public_files'][name] == pin
    old_helper_raw = public(c['base547_restoration_helper'])
    assert digest(old_helper_raw) == BASE_HELPER_SHA
    original = runpy.run_path(str(repo / c['base547_restoration_helper']['path']),
                              run_name='unchanged_accepted547_original_four_source_staging')
    payload, archive_path, recovery547, base_unchanged = original['restore'](
        old_plan, repo, out, download, sha)
    assert recovery547['status'] == 'EXACT_547_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'
    base_recovery = recovery547['base545_recovery']['base541_recovery']['base538_recovery']['base534_recovery']['base296_recovery']['base279_recovery']['base278_recovery']['base261_recovery']['base248_recovery']['base246_recovery']['base245_recovery']['base241_recovery']['base188_recovery']['base148_recovery']
    publisher_raw = public(c['publication_helper'])
    assert digest(publisher_raw) == PUBLISHER_SHA
    publisher = runpy.run_path(str(repo / c['publication_helper']['path']),
                              run_name='unchanged_accepted_target_validator')
    recovered, original_contexts, seen_groups = {}, [], set()
    assert len(c['accepted_after241_groups']) == 1
    for entry in groups:
        group = entry['group']
        group_modules = list(group['modules'])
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
        assert master['completed_targets'] == group_modules
        assert pins['target_order'] == group_modules
        assert master['source_commit'] == group['original_source_commit']
        assert master['modules'] == pins['modules']
        assert len(master['modules']) == group['original_dependency_count']
        assert master['compiler_sha256'] == c['expected_compiler_sha256']
        assert master['checker_sha256'] == c['expected_checker_sha256']
        assert master['checker_commit'] == c['checker_source_commit']
        assert master.get('LEAN_NUM_THREADS') == '1'
        for module, old in master['modules'].items():
            assert module in original326['modules']
            assert pair_tuple(old) == pair_tuple(original326['modules'][module])
            if module in ctx['modules']:
                assert pair_tuple(old) == pair_tuple(ctx['modules'][module])
        originals = publisher['Inputs'](root)
        assert originals.document('strict-object-verification.json', group['master_sha256']) == master
        assert originals.document('source_pins.json', master['manifest_sha256']) == pins
        assert group_modules and set(group_modules) <= ADDED
        for module in group_modules:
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
    # Replace only four unaccepted source slots staged by the exact old caller.
    # Accepted source/object files and immutable repository files stay untouched.
    for module in old_plan['target_order']:
        before = old_plan['targets'][module]
        assert module not in ctx['modules']
        staged = payload / before['source']
        assert staged.is_file() and not staged.is_symlink()
        assert staged.stat().st_size == before['source_bytes']
        assert sha(staged) == before['source_sha256']
        assert not (payload / before['object']).exists()
        staged.unlink()
    # Stage only the three current sources after all accepted copies.
    for module in c['target_order']:
        row = c['targets'][module]
        source = public({'path': row['public_source_path'], 'sha256': row['source_sha256'], 'bytes': row['source_bytes']})
        assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode(), re.M) == row['imports']
        put(payload, row['source'], source)
    expected_files = dict(ctx['files'])
    for module in c['target_order']:
        row = c['targets'][module]
        assert row['source'] not in expected_files
        expected_files[row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert expected_files == c['files'] and len(expected_files) == 1280 + len(c['target_order'])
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
        'status': 'EXACT_550_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
        'base547_recovery': recovery547,
        'accepted_context_sha256': digest(context_raw),
        'base547_context_sha256': digest(base547_raw),
        'known549_context_sha256': digest(known549_raw),
        'original326_context_sha256': digest(original326_raw),
        'copied_original_pairs': 547, 'copied_additional_accepted_pairs': recovered,
        'old_module_records_preserved': True, 'original_receipts_not_rebound': True,
        'dependency_compilations': 0, 'dependency_replays': 0,
        'historical_native_attempts_preserved': c['interrupted_native_attempts'],
    }
    (out / 'accepted550-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
