#!/usr/bin/env python3
"""Copy-only accepted199 restoration: exact accepted175 basis plus all24 original negative batch pairs."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, os, re, runpy

BASE_CONTEXT_SHA = '4a1ce70ca7330687576d066ef89d431e97e90dd4c74a2e13618d3286ade13ba9'
BASE_PLAN_SHA = '678f6bf58a30917a3f6f161ee36b56bf307a56a09a8c19cec4189af8b465607a'
BASE_HELPER_SHA = '9653e30cdecd997f7ad9961814b453a9ee80bb0c90700aa8d93c07de78d192f9'
PUBLISHER_SHA = 'bbc69e609a9b98519cda5af1b029ab442c354934fc5405326d55a2ffef72c7f2'
SMALL = 'P196.UniformSixRelaxationProbe.EvenSmallJumpTurn'
LAST = 'P196.UniformSixRelaxationProbe.EvenEightSixteenLastInlet'
BINARY = 'P196.UniformSixRelaxationProbe.FiniteBinaryMaskProjection'
TERMINAL = 'P196.UniformSixRelaxationProbe.EvenEightSixteenTerminalSix'
LITERAL = 'P196.UniformSixRelaxationProbe.GapBinaryProductCycle'
TERMINAL_EIGHT = 'P196.UniformSixRelaxationProbe.EvenEightSixteenTerminalEight'
ZERO_CORE = 'P196.UniformSixRelaxationProbe.EvenTripleZeroSevenTurn'
ZERO_MASK = 'P196.UniformSixRelaxationProbe.FiniteTripleZeroMaskProjection'
NINTH = 'P196.UniformSixRelaxationProbe.FiniteNinthMaskProjection'
ELEVEN_CORE = 'P196.UniformSixRelaxationProbe.EvenElevenEightSeventeenTurn'
ELEVEN_MASK = 'P196.UniformSixRelaxationProbe.FiniteElevenNinthMaskProjection'
ZERO_LITERAL = 'P196.UniformSixRelaxationProbe.TripleZeroProductCycle'
EIGHTH_LITERAL = 'P196.UniformSixRelaxationProbe.ElevenNinthProductCycle'
SIXTEEN_CORE = 'P196.UniformSixRelaxationProbe.EvenElevenEightSeventeenSixteenTurn'
SIXTEEN_MASK = 'P196.UniformSixRelaxationProbe.FiniteElevenSixteenMaskProjection'
LINKED = 'P196.UniformSixRelaxationProbe.SharedPredecessorSixLinked'
NINTH_LITERAL = 'P196.UniformSixRelaxationProbe.ElevenSixteenProductCycle'
LINKED_SEARCH = 'P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch'
LINKED_MASK = 'P196.UniformSixRelaxationProbe.FiniteLinkedMaskProjection'
HIGH_CORE = 'P196.UniformSixRelaxationProbe.EvenElevenEightSeventeenSixteenHighTailTurn'
HIGH_MASK = 'P196.UniformSixRelaxationProbe.FiniteElevenSixteenHighTailMaskProjection'
TENTH_LITERAL = 'P196.UniformSixRelaxationProbe.ElevenSixteenHighTailProductCycle'
LEGACY_FIVE = {'P196.UniformSixRelaxationProbe.' + name for name in (
    'FinitePhysicalTripleProjection', 'FinitePhysicalGraph', 'StationaryTripleProjection',
    'StationaryGraphSemantics', 'StationaryGraphCertificateCore')}
NEGATIVE_BATCHES = {
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch00",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch01",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch02",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch03",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch04",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch05",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch06",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch07",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch08",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch09",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch10",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch11",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch12",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch13",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch14",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch15",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch16",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch17",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch18",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch19",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch20",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch21",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch22",
    "P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch23",
}
NEW_AFTER152 = {LITERAL, TERMINAL_EIGHT, ZERO_CORE, ZERO_MASK, NINTH, ELEVEN_CORE, ELEVEN_MASK, ZERO_LITERAL, EIGHTH_LITERAL, SIXTEEN_CORE, SIXTEEN_MASK, LINKED, NINTH_LITERAL, LINKED_SEARCH, LINKED_MASK, HIGH_CORE, HIGH_MASK, TENTH_LITERAL} | LEGACY_FIVE | NEGATIVE_BATCHES
ADDED = {SMALL, LAST, BINARY, TERMINAL} | NEW_AFTER152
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
        p = repo.joinpath(*safe(pin['path']).parts)
        assert p.is_file() and not p.is_symlink()
        data = p.read_bytes()
        assert len(data) <= OBJECT_LIMIT
        assert len(data) == pin['bytes'] and digest(data) == pin['sha256']
        watched[p] = (pin['sha256'], pin['bytes'])
        return data
    def put(root, name, data):
        p = root.joinpath(*safe(name).parts)
        p.parent.mkdir(parents=True, exist_ok=True)
        assert not p.exists() and not p.is_symlink()
        with p.open('xb') as stream: stream.write(data)
        p.chmod(0o444)
        return p
    def hardlink(src, root, name):
        p = root.joinpath(*safe(name).parts)
        p.parent.mkdir(parents=True, exist_ok=True)
        assert not p.exists() and not p.is_symlink()
        os.link(src, p)
        return p
    def pair_tuple(row):
        return (row['source_sha256'], row['object_sha256'], row['imports'])
    context_raw = public(c['accepted_context'])
    ctx = json.loads(context_raw)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 199
    assert len(ctx['files']) == 578
    prior = json.loads(public(c['prior_context152']))
    assert len(prior['modules']) == 152 and len(prior['files']) == 485
    assert set(ctx['modules']) == set(prior['modules']) | NEW_AFTER152
    for module, row in prior['modules'].items(): assert ctx['modules'][module] == row
    for member, pin in prior['files'].items(): assert ctx['files'][member] == pin
    assert set(ctx['files']) == set(prior['files']) | {ctx['modules'][module][kind] for module in NEW_AFTER152 for kind in ('source', 'object')}
    assert prior['historical_native_attempts'] == c['interrupted_native_attempts']
    base_plan_raw = public(c['base_plan'])
    assert digest(base_plan_raw) == BASE_PLAN_SHA
    base = json.loads(base_plan_raw)
    assert base['accepted_context']['sha256'] == BASE_CONTEXT_SHA
    assert len(base['modules']) == 148
    assert base['lane'] == 'last_binary'
    assert base['target_order'] == [LAST, BINARY]
    assert base['artifact'] == c['artifact']
    assert base['interrupted_native_attempts'] == c['interrupted_native_attempts']
    for module, row in base['modules'].items():
        assert ctx['modules'][module] == row
    assert set(ctx['modules']) == set(base['modules']) | ADDED
    old_helper_data = public(c['base_restoration_helper'])
    assert digest(old_helper_data) == BASE_HELPER_SHA
    publisher_data = public(c['publication_helper'])
    assert digest(publisher_data) == PUBLISHER_SHA
    assert c['base_restoration_helper']['path'] == base['restoration_helper']['path']
    assert c['publication_helper']['path'] == base['publication_helper']['path']
    original_restore = runpy.run_path(str(repo / c['base_restoration_helper']['path']),
                                     run_name='unchanged_accepted148_restore')
    payload, archive_path, base_recovery, base_unchanged = original_restore['restore'](
        base, repo, out, download, sha)
    publisher = runpy.run_path(str(repo / c['publication_helper']['path']),
                              run_name='unchanged_accepted_target_validator')
    recovered, original_contexts, seen_groups = {}, [], set()
    assert len(c['accepted_output_groups']) == 23
    for group in c['accepted_output_groups']:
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
                assert module in {LAST, BINARY}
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
    assert set(recovered) == ADDED - LEGACY_FIVE
    legacy_code = public(c['legacy_restoration_helper'])
    assert digest(legacy_code) == c['legacy_restoration_helper']['sha256']
    legacy = runpy.run_path(str(repo / c['legacy_restoration_helper']['path']),
                            run_name='copy_only_original_r6_acceptance')
    legacy_pairs, legacy_recovery, legacy_unchanged = legacy['restore'](
        c, repo, payload, out, sha)
    assert set(legacy_pairs) == LEGACY_FIVE and not (set(legacy_pairs) & set(recovered))
    recovered.update(legacy_pairs)
    assert set(recovered) == ADDED
    for name, pin in ctx['files'].items():
        path = payload / name
        assert path.is_file() and not path.is_symlink()
        assert (pin.get('bytes') is None or path.stat().st_size == pin['bytes'])
        assert sha(path) == pin['sha256']
    for module in c['target_order']:
        row = c['targets'][module]
        assert module not in ctx['modules']
        source = public({'path': row['public_source_path'], 'sha256': row['source_sha256'],
                         'bytes': row['source_bytes']})
        put(payload, row['source'], source)
    expected_files = dict(ctx['files'])
    for row in c['targets'].values():
        assert row['source'] not in expected_files
        expected_files[row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert expected_files == c['files'] and len(expected_files) == 579
    expected_objects = {v['object'] for v in ctx['modules'].values()}
    actual_objects = {p.relative_to(payload).as_posix() for p in (payload / 'lib').rglob('*.olean')}
    assert expected_objects == actual_objects
    def unchanged():
        base_unchanged()
        legacy_unchanged()
        for original in original_contexts: original.unchanged()
        for path, (expected, size) in watched.items():
            assert path.is_file() and not path.is_symlink()
            assert path.stat().st_size == size and sha(path) == expected
        for module in ADDED:
            row = ctx['modules'][module]
            assert sha(payload / row['source']) == row['source_sha256']
            assert sha(payload / row['object']) == row['object_sha256']
    unchanged()
    recovery = {
        'status': 'EXACT_199_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
        'base148_recovery': base_recovery,
        'five_original_r6_recovery': legacy_recovery,
        'accepted_context_sha256': digest(context_raw),
        'copied_original_pairs': 148, 'copied_additional_accepted_pairs': recovered,
        'old_module_records_preserved': True, 'original_receipts_not_rebound': True,
        'dependency_compilations': 0, 'dependency_replays': 0,
        'native_unknown_attempts_preserved': c['interrupted_native_attempts'],
    }
    (out / 'accepted199-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
