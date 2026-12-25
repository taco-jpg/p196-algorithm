#!/usr/bin/env python3
"""Copy-only250: unchanged245 restoration, five original accepted pairs, two new sources."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, re, runpy

CONTEXT_SHA = '5d7d6723095caf2ce430d492a6ec9f9cb5bd7ce2ff768cb4848f3dc9af469522'
BASE245_SHA = '11d11a0d2f741b3e4bf31cd3b663e691a294b6c05e93ff2b31ea59eb17865316'
BASE_HELPER_SHA = '20d059f636a817cbc13174b1ca74a6175c57b1a74f5ca6f066cacb135d1d0f53'
MATERIALS_SHA = 'fa08de43f53875a98df96ffc3898dc674340cfed15303090446ed24fff92305c'
CUSTODY_SHA = '99ab42def808bd38adaa6d64fdb31968a27b6c7ac1fc1cf2433a1d0622fa9f30'
OBJECT_LIMIT = 32 * 1024**2
ADDED = {
    'P196.UniformSixRelaxationProbe.NinePairPropagation',
    'P196.UniformSixRelaxationProbe.FirstCellTransition',
    'P196.UniformSixRelaxationProbe.NinePairBoundary',
    'P196.UniformSixRelaxationProbe.EvenSmallJumpSeed',
    'P196.UniformSixRelaxationProbe.EvenZeroInletEnvelope',
}
NEW = [
    'P196.UniformSixRelaxationProbe.NormalizedBoundarySeeds',
    'P196.UniformSixRelaxationProbe.NormalizedZeroInletEnvelope',
]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def safe(name):
    p = PurePosixPath(name)
    assert name and '\\' not in name and not p.is_absolute() and '..' not in p.parts
    assert p.as_posix() == name
    return p

def pair_tuple(row):
    return (row['source_sha256'], row['object_sha256'], row['imports'])

def printed_axioms(raw):
    text = raw.decode('utf-8')
    assert 'sorryAx' not in text
    found = {}
    for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        assert name not in found
        found[name] = [x.strip() for x in values.split(',') if x.strip()]
    return found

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

    context_raw = public(c['accepted_context'])
    base245_raw = public(c['base245_context'])
    materials_raw = public(c['original_boundary_materials'])
    custody_raw = public(c['original_boundary_custody'])
    assert digest(context_raw) == CONTEXT_SHA
    assert digest(base245_raw) == BASE245_SHA
    assert digest(materials_raw) == MATERIALS_SHA
    assert digest(custody_raw) == CUSTODY_SHA
    ctx, base245 = json.loads(context_raw), json.loads(base245_raw)
    materials, custody = json.loads(materials_raw), json.loads(custody_raw)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 250
    assert len(ctx['files']) == 680
    assert len(base245['modules']) == 245 and len(base245['files']) == 670
    assert set(ctx['modules']) == set(base245['modules']) | ADDED
    assert set(custody['pairs']) == ADDED
    assert materials['accepted_context']['sha256'] == CONTEXT_SHA
    assert materials['original_custody']['sha256'] == CUSTODY_SHA
    assert len(materials['groups']) == 5
    assert {g['module'] for g in materials['groups']} == ADDED
    for module, row in base245['modules'].items():
        assert ctx['modules'][module] == row
    for name, pin in base245['files'].items():
        assert ctx['files'][name] == pin
    expected_accepted = dict(base245['files'])
    for module in ADDED:
        row = ctx['modules'][module]
        assert row == custody['pairs'][module]
        assert row['new_compilation'] is False
        for kind in ('source', 'object'):
            assert row[kind] not in expected_accepted
            pin = ctx['files'][row[kind]]
            assert pin['sha256'] == row[kind + '_sha256']
            assert pin.get('bytes') in (None, row[kind + '_bytes'])
            expected_accepted[row[kind]] = pin
    assert expected_accepted == ctx['files']
    assert ctx['runtime']['compiler_sha256'] == c['expected_compiler_sha256']
    assert ctx['runtime']['checker_sha256'] == c['expected_checker_sha256']
    assert ctx['runtime']['checker_commit'] == c['checker_source_commit']
    assert c['target_order'] == NEW and set(c['targets']) == set(NEW)
    assert not set(NEW) & set(ctx['modules'])

    # Preserve the unchanged245 restorer's ONE-new-source staging contract.
    # Its own unchanged241/188/148 delegates and all original qualifiers remain.
    base_plan = copy.deepcopy(c)
    base_plan['accepted_context'] = c['base245_context']
    base_plan['restoration_helper'] = c['base245_restoration_helper']
    base_plan['verified_dependency_count'] = 245
    base_plan['modules'] = base245['modules']
    base_plan['target_order'] = NEW[:1]
    base_plan['targets'] = {NEW[0]: c['targets'][NEW[0]]}
    base_plan['files'] = dict(base245['files'])
    first = c['targets'][NEW[0]]
    assert first['source'] not in base_plan['files']
    base_plan['files'][first['source']] = {
        'sha256': first['source_sha256'], 'bytes': first['source_bytes']}
    assert len(base_plan['files']) == 671
    helper_raw = public(c['base245_restoration_helper'])
    assert digest(helper_raw) == BASE_HELPER_SHA
    original = runpy.run_path(str(repo / c['base245_restoration_helper']['path']),
                              run_name='unchanged_original_accepted245_restore')
    payload, archive_path, recovery245, base_unchanged = original['restore'](
        base_plan, repo, out, download, sha)
    assert recovery245['status'] == 'EXACT_245_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'
    evidence_root = out / 'original-boundary-five'
    assert not evidence_root.exists() and not evidence_root.is_symlink()
    evidence_root.mkdir()
    recovered = {}

    for group in materials['groups']:
        module = group['module']
        assert module in ADDED and module not in recovered
        row = ctx['modules'][module]
        assert group['original_provenance'] == row['provenance']
        assert group['kind'] in ('hosted', 'native')
        roles = group['roles']
        raw_records = {}
        local_evidence = evidence_root / module.rsplit('.', 1)[1]
        local_evidence.mkdir()
        for member, pin in group['records'].items():
            data = public(pin)
            raw_records[member] = data
            put(local_evidence, member, data)
        master = json.loads(raw_records[roles['master']])
        target = json.loads(raw_records[roles['target']])
        config = json.loads(raw_records[roles['config']])
        provenance = row['provenance']
        assert digest(raw_records[roles['master']]) == provenance['master']['sha256']
        assert digest(raw_records[roles['target']]) == provenance['target']['sha256']
        assert provenance['selector'] == ['targets', module]
        assert master['status'] == 'passed'
        assert set(master['targets']) == {module}
        assert master['targets'][module] == target
        assert master['completed_targets'] == [module]
        assert target['module'] == module
        assert target['status'] == 'passed' and target['stage'] == 'complete'
        assert config['target_order'] == [module]
        assert set(config['targets']) == {module}
        binding = config['targets'][module]
        assert target['source_sha256'] == binding['source_sha256'] == row['source_sha256']
        assert target['object_sha256'] == row['object_sha256']
        for key in ('source', 'object', 'imports'):
            assert binding[key] == row[key]
        assert target['endpoints'] == binding['endpoints'] == provenance['endpoints']
        assert target['axioms'] == target['build_axioms'] == provenance['axioms']
        assert set(target['axioms']) == set(target['endpoints'])
        for values in target['axioms'].values():
            assert set(values) <= {'propext', 'Classical.choice', 'Quot.sound'}
        for key in ('source_unchanged', 'object_unchanged',
                    'object_unchanged_after_replay',
                    'strict_object_and_replayed_object_identical'):
            assert target[key] is True
        assert master['strict_objects_and_replayed_objects_identical'] is True
        assert master['compiler_sha256'] == config['expected_compiler_sha256'] == c['expected_compiler_sha256']
        assert master['checker_sha256'] == config['expected_checker_sha256'] == c['expected_checker_sha256']
        assert master['checker_commit'] == config['checker_source_commit'] == c['checker_source_commit']
        assert config['dependency_compilation_permitted'] is False
        assert config['dependency_replay_repeated'] is False
        assert config['main_mutation_permitted'] is False

        if group['kind'] == 'hosted':
            assert module == 'P196.UniformSixRelaxationProbe.NinePairPropagation'
            assert provenance['native_session'] is None
            assert provenance['original_run'] == 51597715329
            assert master['source_commit'] == provenance['publication_commit']
            assert master['dependency_compilation'] is False
            assert master['dependency_replays_repeated'] is False
            assert master['old_receipts_rebound'] is False
            assert digest(raw_records[roles['config']]) == master['manifest_sha256']
            original_modules = master['modules']
            assert master['compiler'] == group['compiler']
            assert master['checker'] == group['checker']
            publication = json.loads(raw_records['PUBLICATION.json'])
            assert publication['accepted_run_id'] == provenance['original_run']
            assert publication['accepted_receipt_commit'] == provenance['original_receipt_commit']
        else:
            # These are ORIGINAL native sessions, not hosted jobs or rebound receipts.
            assert provenance['original_run'] is None
            assert provenance['original_receipt_commit'] is None
            assert isinstance(provenance['native_session'], int) and provenance['native_session'] > 0
            assert 'source_commit' not in master
            assert master['source_module'] == module
            assert master['old_module_compilations'] == 0
            assert master['old_module_replays'] == 0
            assert digest(raw_records[roles['config']]) == master['config_sha256']
            assert digest(raw_records[roles['helper']]) == master['helper_sha256']
            assert digest(raw_records[roles['restoration']]) == master['restore_sha256']
            original_modules = master['context']['modules']
            assert master['context']['source_object_pairs'] == len(original_modules)
        assert original_modules == config['modules']
        assert len(original_modules) == provenance['original_dependency_count']
        for name, old in original_modules.items():
            assert name in ctx['modules']
            assert pair_tuple(old) == pair_tuple(ctx['modules'][name])

        original_output = group['original_output']
        original_path = PurePosixPath(original_output)
        assert original_path.is_absolute() and '..' not in original_path.parts
        assert original_output == original_path.as_posix()
        assert target['source'] == original_output + '/payload/' + row['source']
        assert target['object'] == original_output + '/payload/' + row['object']
        assert master['actions'] == [target['build'], target['replay'], target['endpoint_audit']]
        prefix = roles['action_prefix']
        for key, stem in [('build', 'strict-build-0'),
                          ('replay', 'official-same-object-replay-0'),
                          ('endpoint_audit', 'audit-imported-endpoints-0')]:
            action = target[key]
            assert action['name'] == stem
            assert action['exit_code'] == 0 and action['status'] == 'passed'
            assert action['wall_timeout'] is False
            assert action['cpu_limit_seconds'] == 1200 and action['wall_limit_seconds'] == 1210
            assert action['address_space_limit_bytes'] == 8 * 1024**3
            assert action['LEAN_NUM_THREADS'] == '1' and len(action['cpu_affinity']) == 1
            assert action['cwd'] == original_output + '/payload/sources'
            assert action['LEAN_PATH'] == original_output + '/payload/lib'
            assert action['log'] == original_output + '/' + stem + '.log'
            log_raw = raw_records[prefix + stem + '.log']
            assert digest(log_raw) == action['log_sha256']
            if group['kind'] == 'native':
                assert json.loads(raw_records[prefix + stem + '.json']) == action
            else:
                # Original hosted report contains embedded action records only.
                assert prefix + stem + '.json' not in raw_records
            if key == 'build':
                expected = [group['compiler'], '-j1', '-DwarningAsError=true',
                            '-o', target['object'], target['source']]
                assert printed_axioms(log_raw) == target['axioms']
            elif key == 'replay':
                expected = [group['checker'], module]
            else:
                expected = [group['compiler'], '-j1', '-DwarningAsError=true',
                            original_output + '/AuditTarget0.lean']
                assert printed_axioms(log_raw) == target['axioms']
            assert action['command'] == expected
        audit_source = raw_records[roles['audit_source']]
        assert digest(audit_source) == target['audit_source_sha256']
        assert re.findall(r'^import\s+(\S+)$', audit_source.decode(), re.M) == [module]
        assert re.findall(r'^#print axioms\s+(\S+)$', audit_source.decode(), re.M) == target['endpoints']

        source = public(group['source'])
        assert digest(source) == row['source_sha256'] and len(source) == row['source_bytes']
        assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode(), re.M) == row['imports']
        encoded = public(group['encoded_object'])
        encoding = provenance['encoding']
        assert group['encoded_object']['blob'] == encoding['blob']
        assert digest(encoded) == encoding['sha256'] and len(encoded) == encoding['bytes']
        compressed = base64.b64decode(b''.join(encoded.split()), validate=True)
        assert digest(compressed) == encoding['gzip_sha256']
        assert len(compressed) == encoding['gzip_bytes']
        assert 0 < row['object_bytes'] <= OBJECT_LIMIT
        with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode='rb') as stream:
            obj = stream.read(row['object_bytes'] + 1)
        assert len(obj) == row['object_bytes'] and digest(obj) == row['object_sha256']
        put(payload, row['source'], source)
        put(payload, row['object'], obj)
        recovered[module] = {
            'source_sha256': row['source_sha256'],
            'object_sha256': row['object_sha256'], 'object_bytes': row['object_bytes'],
            'master_sha256': provenance['master']['sha256'],
            'target_sha256': provenance['target']['sha256'],
            'original_kind': group['kind'], 'original_run': provenance['original_run'],
            'native_session': provenance['native_session'],
            'publication_commit': provenance['publication_commit'],
            'original_receipt_commit': provenance['original_receipt_commit'],
            'original_output': original_output, 'original_master_status': master['status'],
            'raw_receipts_rewritten': False, 'old_compiler_calls': 0, 'old_replay_calls': 0,
        }

    assert set(recovered) == ADDED
    second = c['targets'][NEW[1]]
    second_pin = {'path': second['public_source_path'], 'blob': second['source_blob'],
                  'sha256': second['source_sha256'], 'bytes': second['source_bytes']}
    second_raw = public(second_pin)
    assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', second_raw.decode(), re.M) == second['imports']
    put(payload, second['source'], second_raw)
    expected_files = dict(ctx['files'])
    for module in NEW:
        row = c['targets'][module]
        assert row['source'] not in expected_files
        expected_files[row['source']] = {
            'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert expected_files == c['files'] and len(expected_files) == 682
    for name, pin in expected_files.items():
        path = payload / name
        assert path.is_file() and not path.is_symlink()
        assert pin.get('bytes') is None or path.stat().st_size == pin['bytes']
        assert sha(path) == pin['sha256']
    expected_objects = {row['object'] for row in ctx['modules'].values()}
    actual_objects = {path.relative_to(payload).as_posix()
                      for path in (payload / 'lib').rglob('*.olean')}
    assert expected_objects == actual_objects and len(expected_objects) == 250

    def unchanged():
        base_unchanged()
        for path, (expected, size) in watched.items():
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size == size and sha(path) == expected
        for group in materials['groups']:
            evidence = evidence_root / group['module'].rsplit('.', 1)[1]
            for member, pin in group['records'].items():
                path = evidence / member
                assert path.is_file() and not path.is_symlink()
                assert path.stat().st_size == pin['bytes'] and sha(path) == pin['sha256']
        for module in ADDED:
            row = ctx['modules'][module]
            assert sha(payload / row['source']) == row['source_sha256']
            assert sha(payload / row['object']) == row['object_sha256']
    unchanged()
    recovery = {
        'status': 'EXACT_250_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
        'base245_recovery': recovery245,
        'accepted_context_sha256': digest(context_raw),
        'base245_context_sha256': digest(base245_raw),
        'original_boundary_materials_sha256': digest(materials_raw),
        'original_boundary_custody_sha256': digest(custody_raw),
        'copied_original_pairs': 245, 'copied_additional_accepted_pairs': recovered,
        'original_hosted_and_native_provenance_preserved': True,
        'old_module_records_preserved': True, 'original_receipts_not_rebound': True,
        'historical_failures_preserved_in_original_records': True,
        'dependency_compilations': 0, 'dependency_replays': 0,
        'historical_native_attempts_preserved': c['interrupted_native_attempts'],
    }
    (out / 'accepted250-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
