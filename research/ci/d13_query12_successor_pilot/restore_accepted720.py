#!/usr/bin/env python3
"""Copy720 accepted pairs: unchanged634 delegate, 29 original groups, nine fresh pilot sources."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, os, re, runpy

CONTEXT_SHA = 'a2df035da4ed5c4a5fa2cfc858effcc631bdbe0897e9766d97735e86773d98c0'
BASE634_SHA = '36d777531023a43f1eaaf007b6d66a9720f92503dd51462c8510aeacff514170'
BASE_HELPER_SHA = '70f24359ac0bec5d6641f7f0fc1033779dbcc9e9f991ead675799089c966cc8b'
BASE_CALLER_SHA = 'bc1ff8d46249898d60307660eb1587d03e1f581618037c3e887d18a570a23b97'
HISTORICAL588_SHA = '382152ae9be2d2d3df5790b08cd6f6a100fe770aeb1e61203cfc6d82a6bcb854'
PUBLISHER_SHA = 'dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3'
OBJECT_LIMIT = 32 * 1024**2
LAST = 'P196.UniformSixRelaxationProbe.EvenEightSixteenLastInlet'
BINARY = 'P196.UniformSixRelaxationProbe.FiniteBinaryMaskProjection'
ADDED_ORDER = ["P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Certificate","P196.UniformSixRelaxationProbe.FiniteThreeColumnCodec","P196.UniformSixRelaxationProbe.FiniteSingletonPrefixCodec","P196.UniformSixRelaxationProbe.FiniteBinaryLastIntervalCodec","P196.UniformSixRelaxationProbe.FiniteInheritedNinthMaskCodec","P196.UniformSixRelaxationProbe.FiniteInheritedTripleZeroMaskCodec","P196.UniformSixRelaxationProbe.FiniteInheritedHighTailMaskCodec","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.All","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch01","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch02","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch03","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch04","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch05","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch06","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch07","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch08","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch09","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch10","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch11","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch12","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch13","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch14","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch15","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch16","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch17","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch18","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch19","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch20","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch21","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch22","P196.UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch23","P196.UniformSixRelaxationProbe.SavedSixSuccessorCoverage","P196.UniformSixRelaxationProbe.OriginalSavedSixNegativeSupport","P196.UniformSixRelaxationProbe.RetainedFourArrowSavedFive","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate","P196.UniformSixRelaxationProbe.SavedSixSuccessorTables","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block00","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block01","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block02","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block03","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block04","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block05","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block06","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block07","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block08","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block09","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block10","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block11","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block12","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block13","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block14","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block15","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block16","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block17","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block18","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block19","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block20","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block21","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block22","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block23","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block24","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block25","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block26","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block27","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block28","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block29","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block30","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block31","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block32","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block33","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block34","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block35","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block36","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block37","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block38","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block39","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block40","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block41","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block42","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block43","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block44","P196.UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block45","P196.UniformSixRelaxationProbe.FinitePhysicalInheritedSingletonMonitors","P196.UniformSixRelaxationProbe.FinitePhysicalInheritedMaskMonitors","P196.UniformSixRelaxationProbe.FiniteInheritedEightAdmission","P196.UniformSixRelaxationProbe.FiniteInheritedEightEncoding"]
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
    base634_raw = public(c['base634_context'])
    assert digest(context_raw) == CONTEXT_SHA
    assert digest(base634_raw) == BASE634_SHA
    ctx, base634 = json.loads(context_raw), json.loads(base634_raw)
    assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 720
    assert len(ctx['files']) == 1620
    assert len(base634['modules']) == 634 and len(base634['files']) == 1448
    assert set(ctx['modules']) == set(base634['modules']) | ADDED
    for module, row in base634['modules'].items():
        assert ctx['modules'][module] == row
    for name, pin in base634['files'].items():
        assert ctx['files'][name] == pin
    assert ctx['runtime'] == base634['runtime']
    assert ctx['runtime']['compiler_sha256'] == c['expected_compiler_sha256']
    assert ctx['runtime']['checker_sha256'] == c['expected_checker_sha256']
    assert ctx['runtime']['checker_commit'] == c['checker_source_commit']
    expected_accepted = dict(base634['files'])
    for module in ADDED_ORDER:
        row = ctx['modules'][module]
        assert row['new_compilation'] is False
        for kind in ('source', 'object'):
            assert row[kind] not in expected_accepted
            pin = ctx['files'][row[kind]]
            assert pin == {'sha256': row[kind + '_sha256'], 'bytes': row[kind + '_bytes']}
            expected_accepted[row[kind]] = pin
    assert expected_accepted == ctx['files']

    # The unchanged copy634 delegate receives its exact original caller.
    # It stages the already accepted Certificate source, then this wrapper copies its object.
    assert 1 <= len(c['target_order']) <= 17
    assert set(c['targets']) == set(c['target_order'])
    assert not set(c['targets']) & set(ctx['modules'])
    copy_plan = json.loads(public(c['copy_plan']))
    assert copy_plan['accepted_context']['sha256'] == CONTEXT_SHA
    assert copy_plan['base_context']['sha256'] == BASE634_SHA
    assert copy_plan['added_order'] == ADDED_ORDER
    assert c['target_order'] == copy_plan['cohorts'][c['lane']]['target_order']
    groups = copy_plan['groups']
    assert len(groups) == 29
    assert [module for entry in groups for module in entry['group']['modules']] == ADDED_ORDER
    historical_raw = public(c['historical_saved_six_context'])
    assert digest(historical_raw) == HISTORICAL588_SHA
    historical = json.loads(historical_raw)
    assert len(historical['modules']) == 588
    for key in ('compiler_sha256', 'checker_sha256', 'checker_commit'):
        assert historical['runtime'][key] == ctx['runtime'][key]
    dependency_contexts = {CONTEXT_SHA: ctx, HISTORICAL588_SHA: historical}
    for entry in groups:
        group = entry['group']
        assert json.loads(public(entry['group_pin'])) == group
        assert group['dependency_context_sha256'] in dependency_contexts
        assert group['original_master_status'] in ('passed', 'failed')
        assert set(group['modules']) <= set(group['original_completed_targets'])
    original_caller_raw = public(c['base634_original_caller'])
    assert digest(original_caller_raw) == BASE_CALLER_SHA
    assert c['base634_original_caller'] == copy_plan['base634_original_caller']
    old_plan = json.loads(original_caller_raw)
    assert old_plan['status'] == 'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT'
    assert old_plan['accepted_context'] == c['base634_context']
    assert old_plan['modules'] == base634['modules']
    assert old_plan['restoration_helper'] == c['base634_restoration_helper'] == copy_plan['base634_helper']
    assert old_plan['verified_dependency_count'] == 634
    assert old_plan['copy_plan'] == c['base634_copy_plan']
    assert old_plan['target_order'] == copy_plan['base634_original_target_order']
    assert old_plan['targets'] == copy_plan['base634_original_targets']
    assert len(old_plan['target_order']) == 1
    staged_files = dict(base634['files'])
    for module in old_plan['target_order']:
        row = old_plan['targets'][module]
        assert module in ADDED
        assert row['source_sha256'] == ctx['modules'][module]['source_sha256']
        assert row['source_bytes'] == ctx['modules'][module]['source_bytes']
        assert row['imports'] == ctx['modules'][module]['imports']
        staged_files[row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert old_plan['files'] == staged_files
    for name, pin in old_plan['public_files'].items():
        assert c['public_files'][name] == pin
    old_helper_raw = public(c['base634_restoration_helper'])
    assert digest(old_helper_raw) == BASE_HELPER_SHA
    original = runpy.run_path(str(repo / c['base634_restoration_helper']['path']),
                              run_name='unchanged_accepted634_original_caller')
    payload, archive_path, recovery634, base_unchanged = original['restore'](
        old_plan, repo, out, download, sha)
    assert recovery634['status'] == 'EXACT_634_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'
    base_recovery = recovery634['base545_recovery']['base541_recovery']['base538_recovery']['base534_recovery']['base296_recovery']['base279_recovery']['base278_recovery']['base261_recovery']['base248_recovery']['base246_recovery']['base245_recovery']['base241_recovery']['base188_recovery']['base148_recovery']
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
        assert not root.is_symlink()
        assert root.exists() is group['reuse_existing_original_root']
        if root.exists():
            assert root.is_dir()
        else:
            root.mkdir()
        raw_records = {}
        for member, pin in group['records'].items():
            data = public(pin)
            raw_records[member] = data
            existing = root.joinpath(*safe(member).parts)
            if existing.exists():
                assert group['reuse_existing_original_root']
                assert existing.is_file() and not existing.is_symlink()
                assert existing.read_bytes() == data
            else:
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
        assert master['completed_targets'] == group['original_completed_targets']
        assert master['target_order'] == pins['target_order'] == group['original_target_order']
        assert group['modules'] == [name for name in pins['target_order'] if name in set(group['modules'])]
        assert set(group['modules']) <= set(master['completed_targets'])
        assert master['source_commit'] == group['original_source_commit']
        assert master['modules'] == pins['modules']
        assert len(master['modules']) == group['original_dependency_count']
        assert master['compiler_sha256'] == c['expected_compiler_sha256']
        assert master['checker_sha256'] == c['expected_checker_sha256']
        assert master['checker_commit'] == c['checker_source_commit']
        assert master.get('LEAN_NUM_THREADS') == '1'
        dependency_context = dependency_contexts[group['dependency_context_sha256']]
        for module, old in master['modules'].items():
            assert module in dependency_context['modules']
            assert pair_tuple(old) == pair_tuple(dependency_context['modules'][module])
            if module in ctx['modules']:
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
        staged = put(payload, row['source'], source)
        assert staged.is_file() and not staged.is_symlink()
        assert staged.read_bytes() == source
        assert not (payload / row['object']).exists()
    expected_files = dict(ctx['files'])
    for module in c['target_order']:
        row = c['targets'][module]
        assert row['source'] not in expected_files
        expected_files[row['source']] = {'sha256': row['source_sha256'], 'bytes': row['source_bytes']}
    assert expected_files == c['files'] and len(expected_files) == 1620 + len(c['target_order'])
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
        'status': 'EXACT_720_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',
        'base634_recovery': recovery634,
        'accepted_context_sha256': digest(context_raw),
        'base634_context_sha256': digest(base634_raw),
        'copied_original_pairs': 634, 'copied_additional_accepted_pairs': recovered,
        'old_module_records_preserved': True, 'original_receipts_not_rebound': True,
        'dependency_compilations': 0, 'dependency_replays': 0,
        'historical_native_attempts_preserved': c['interrupted_native_attempts'],
    }
    (out / 'accepted720-recovery.json').write_text(json.dumps(recovery, indent=2) + '\n')
    return payload, archive_path, recovery, unchanged
