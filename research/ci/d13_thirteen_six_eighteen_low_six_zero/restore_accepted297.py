#!/usr/bin/env python3
"""Copy-only297 from exact288 source staging plus nine original accepted pairs; twenty-one new factored targets."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, os, re, runpy

CONTEXT_SHA = "b11f5edf96fb4a68eff1e1fe25c0f2da970dd9d9206166050b2c350ab26e632a"
BASE288_SHA = "1820ea65bfbebc4897dd2e57744a7234896bdf270ab407af7527e9a24228b90b"
BASE_HELPER_SHA = "34db7573d7e33e77301c42c89cc970ea3cc34e398b34eb0aaa680818fecf97b6"
PUBLISHER_SHA = "dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3"
OBJECT_LIMIT = 32 * 1024**2
LAST = 'P196.UniformSixRelaxationProbe.EvenEightSixteenLastInlet'
BINARY = 'P196.UniformSixRelaxationProbe.FiniteBinaryMaskProjection'
ADDED = set([
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part000",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part001",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part002",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part003",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part004",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part005",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part006",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part007"
])
NEW = [
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part000",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part001",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part002",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part003",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part004",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part005",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part006",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part000",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part001",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part002",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part003",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part004",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part005",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part006",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part007",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part008",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part009",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part010",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part011",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part012",
  "P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZero"
]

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
    base288_raw = public(c['base288_context'])
    assert digest(context_raw) == CONTEXT_SHA
    assert digest(base288_raw) == BASE288_SHA
    ctx, base288 = json.loads(context_raw), json.loads(base288_raw)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 297
    assert len(ctx['files']) == 774
    assert len(base288['modules']) == 288 and len(base288['files']) == 756
    assert set(ctx['modules']) == set(base288['modules']) | ADDED
    for prior in (base288,):
        for module, row in prior['modules'].items():
            assert ctx['modules'][module] == row
        for name, pin in prior['files'].items():
            assert ctx['files'][name] == pin
    assert ctx['runtime']['compiler_sha256'] == c['expected_compiler_sha256']
    assert ctx['runtime']['checker_sha256'] == c['expected_checker_sha256']
    assert ctx['runtime']['checker_commit'] == c['checker_source_commit']
    expected_accepted = dict(base288['files'])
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

    # The288 delegate stages only the exact already accepted Rules source.
    # Copy all nine original accepted objects, then stage twenty-one genuinely new sources.
    assert c['target_order'] == NEW and set(c['targets']) == set(NEW)
    assert not set(NEW) & set(ctx['modules'])
    assert len(c['accepted_after288_groups']) == 1
    assert {m for g in c['accepted_after288_groups'] for m in g['modules']} == ADDED
    old_plan = json.loads(public(c['base288_plan']))
    assert old_plan['accepted_context'] == c['base288_context']
    assert old_plan['restoration_helper'] == c['base288_restoration_helper']
    assert old_plan['verified_dependency_count'] == 288
    assert old_plan['modules'] == base288['modules']
    assert old_plan['target_order'] == c['historical_rules_source_order']
    assert old_plan['targets'] == c['historical_rules_source_targets']
    assert set(old_plan['target_order']) <= ADDED and len(old_plan['target_order']) == 1
    expected_old_files = dict(base288['files'])
    for module in old_plan['target_order']:
        prior = old_plan['targets'][module]
        row = ctx['modules'][module]
        assert prior['source'] == row['source'] and prior['object'] == row['object']
        assert prior['source_sha256'] == row['source_sha256']
        assert prior['source_bytes'] == row['source_bytes'] and prior['imports'] == row['imports']
        assert prior['source'] not in expected_old_files
        expected_old_files[prior['source']] = {'sha256': prior['source_sha256'], 'bytes': prior['source_bytes']}
    assert old_plan['files'] == expected_old_files and len(expected_old_files) == 757
    old_helper_raw = public(c['base288_restoration_helper'])
    assert digest(old_helper_raw) == BASE_HELPER_SHA
    original = runpy.run_path(str(repo / c['base288_restoration_helper']['path']),
                              run_name='accepted288_original_rules_source_restore')
    payload, archive_path, recovery288, base_unchanged = original['restore'](
        old_plan, repo, out, download, sha)
    assert recovery288['status'] == 'EXACT_288_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'
    base_recovery = recovery288['base287_recovery']['base281_recovery']['base275_recovery']['base270_recovery']['base250_recovery']['base245_recovery']['base241_recovery']['base188_recovery']['base148_recovery']
    publisher_raw = public(c['publication_helper'])
    assert digest(publisher_raw) == PUBLISHER_SHA
    publisher = runpy.run_path(str(repo / c['publication_helper']['path']),
                              run_name='unchanged_accepted_target_validator')
    recovered, original_contexts, seen_groups = {}, [], set()
    assert len(c['accepted_after288_groups']) == 1
    for group in c['accepted_after288_groups']:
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
            provenance = row['provenance']
            if module == 'P196.UniformSixRelaxationProbe.SeventeenTenRowGapProductCycle':
                # Preserve this original nested provenance schema unchanged.
                assert provenance['original_master'] == group['records']['strict-object-verification.json']
                assert provenance['original_target'] == group['records']['target-' + str(index) + '.json']
                master_hash = provenance['original_master']['sha256']
                target_hash = provenance['original_target']['sha256']
            else:
                master_hash = provenance['master_sha256']
                target_hash = provenance['target_sha256']
            assert master_hash == group['master_sha256']
            assert target_hash == digest(raw_records['target-' + str(index) + '.json'])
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
                assert module in ADDED  # preserve any already staged exact accepted source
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
                'target_sha256': target_hash,
                'original_master_status': master['status'], 'original_output': str(root),
                'selected_raw_target_and_actions_unchanged': True,
                'source_object_same_as_original_accepted_bytes': True,
                'old_compiler_calls': 0, 'old_replay_calls': 0,
            }
        originals.unchanged()
        original_contexts.append(originals)
    assert set(recovered) == ADDED
    # All nine exact accepted prerequisite pairs are now restored.
    # Stage only the twenty-one new factored source modules.
    for module in NEW:
        row = c['targets'][module]
        data = public({'path': row['public_source_path'],
                       'sha256': row['source_sha256'], 'bytes': row['source_bytes']})
        assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', data.decode(), re.M) == row['imports']
        put(payload, row['source'], data)
    expected_files = dict(ctx['files'])
    for module in c['target_order']:
        row = c['targets'][module]
        assert row['source'] not in expected_files
        expected_files[row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert expected_files == c['files'] and len(expected_files) == 795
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
        'status': 'EXACT_297_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
        'base288_recovery': recovery288,
        'accepted_context_sha256': digest(context_raw),
        'base288_context_sha256': digest(base288_raw),
        'copied_original_pairs': 288, 'copied_additional_accepted_pairs': recovered,
        'old_module_records_preserved': True, 'original_receipts_not_rebound': True,
        'dependency_compilations': 0, 'dependency_replays': 0,
        'historical_native_attempts_preserved': c['interrupted_native_attempts'],
    }
    (out / 'accepted297-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
