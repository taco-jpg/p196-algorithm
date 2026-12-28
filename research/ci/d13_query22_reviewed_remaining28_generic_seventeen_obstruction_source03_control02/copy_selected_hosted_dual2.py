#!/usr/bin/env python3
"""Restore two already accepted hosted pairs from pinned saved bytes; never invoke a proof."""
from pathlib import Path, PurePosixPath
import base64, copy, gzip, hashlib, io, json, os, re, runpy, stat

OBJECT_LIMIT = 32 * 1024**2
FIXED = json.loads(r'''{
  "selected_modules": [
    "P196.UniformSixRelaxationProbe.NinePairDualPropagation",
    "P196.UniformSixRelaxationProbe.NinePairDualBoundary"
  ],
  "pins": {
    "original_basis": {
      "blob": "8b903cb716c8540a62e91e122b1b2c647b8d4eb2",
      "sha256": "5bd6738deecd7da5cca03a329f9e129e34006f3ea629ec996ab7822dc39f0a45",
      "bytes": 2234740
    },
    "reference_context": {
      "blob": "0745409744c167a0fcfce772969f16de939efebd",
      "sha256": "0d3e6a613e51dccff4b610da740079fb15ba6ecb617ef6e8668b8a591c9fedd2",
      "bytes": 2258136
    },
    "group": {
      "blob": "bdca23c1642ad4ba1e9f45377882ed34d9bebb03",
      "sha256": "ed181a56358a87e2c8f67d1867bf250b9a61d07f78d03a0f645910e115dce8d0",
      "bytes": 44265
    },
    "full": {
      "blob": "fb34de1e8db483ddf7501b777d71d6ff6a15ad61",
      "sha256": "fd3c01a39685c5142eace0f387632d65b5b6736f6815088cad7630c1346d4f7f",
      "bytes": 55503
    },
    "byte": {
      "blob": "4f1cde7c00905f17287cdf7e478bf8379b50c9ff",
      "sha256": "10b277063831153ef213451278672808d2dd8fac5372609f64b6a84dd0e61a9f",
      "bytes": 6693
    },
    "handoff": {
      "blob": "5dffce073eccb3dfacd4823e24c961cfd6120bc0",
      "sha256": "145a283dd045da26f17d5e42b78c2195b85913db83c76d653906cbe3e1ab7c52",
      "bytes": 13552
    },
    "dependency_compatibility": {
      "blob": "8e73709abcef3fcd1fa780fb571bb731d5631941",
      "sha256": "c60a643c68251580fb36b37e0758edc7f127c35e281b6328268d5eabae287c65",
      "bytes": 131447
    },
    "publication_helper": {
      "blob": "4769e9e39be70f0fae9a93d5aa778e9a9f834209",
      "sha256": "dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3",
      "bytes": 19641
    }
  },
  "original_run": {
    "id": 52031730049,
    "job_id": 160879610634,
    "attempt": 1,
    "head": "d074c9a65db558fee2446231aef7a41763a1d148",
    "tree": "478b60eb0dc1c30245a1903d475ffce62e575427",
    "branch": "research/d13-nine-pair-dual-ci",
    "workflow": ".github/workflows/research-d13-nine-pair-dual-ci.yml",
    "event": "push",
    "job_name": "verify (chain, 42c605fd84734933144cbb3f85cf4996ed12a93c1b90d1b3a02a7b870c8eacd0)"
  },
  "original_receipt": "f76812f9934c3d68f40e1fedf480fb9f0c117d2c",
  "original_output": "/home/runner/work/_temp/d13-nine-pair-dual-chain",
  "dependency_count": 120,
  "reference_counts": {
    "basis_modules": 356,
    "basis_files": 892,
    "accepted_modules": 358,
    "accepted_files": 896
  },
  "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
  "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
  "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
  "validator_sha256": "17b8dc470d73248c55e3579042a52dfea86badd773104e0cf2d48cd3bfa4d681"
}''')
ADDED = set(FIXED['selected_modules'])

def digest(data):
    return hashlib.sha256(data).hexdigest()

def safe(name):
    p = PurePosixPath(name)
    assert name and '\\' not in name and not p.is_absolute()
    assert all(x not in ('', '.', '..') for x in name.split('/'))
    assert p.as_posix() == name
    return p

def checked_file(root, name):
    p = root
    parts = safe(name).parts
    for i, part in enumerate(parts):
        p = p / part
        mode = p.lstat().st_mode
        assert not stat.S_ISLNK(mode)
        assert stat.S_ISREG(mode) if i == len(parts)-1 else stat.S_ISDIR(mode)
    return p

def pair_tuple(row):
    return (row['source_sha256'], row['object_sha256'], row['imports'])

def write_new_json(root, name, value):
    path = root / safe(name)
    path.parent.mkdir(parents=True, exist_ok=True)
    assert not path.exists() and not path.is_symlink()
    with path.open('x', encoding='utf-8', newline='\n') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())
    return path

def validate_and_copy_original(c, repo, payload, out, base_recovery, ctx, public, put, hardlink, publisher):
    recovered, original_contexts, seen_groups = {}, [], set()
    assert len(c['accepted_after322_groups']) == 1
    for group in c['accepted_after322_groups']:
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
    assert set(recovered) == ADDED and len(original_contexts) == 1
    return recovered, original_contexts

def restore_selected_hosted_dual(caller, repo, payload, out, base_recovery):
    """Use an original reference context for custody; compare every actual import to the current basis."""
    assert isinstance(caller, dict) and isinstance(base_recovery, dict)
    repo, payload, out = Path(repo), Path(payload), Path(out)
    assert repo.is_absolute() and payload.is_absolute() and out.is_absolute()
    for root in (repo, payload, out):
        assert root.is_dir() and not root.is_symlink()
    assert payload.is_relative_to(out)
    assert out.parent == Path(os.environ['RUNNER_TEMP']).resolve()
    assert Path(base_recovery['original_paths_preserved_under']).is_absolute()
    watched = {}

    def public(pin):
        assert isinstance(pin, dict) and set(('path', 'sha256', 'bytes')) <= set(pin)
        assert caller['public_files'][pin['path']] == {'sha256': pin['sha256'], 'bytes': pin['bytes']}
        assert type(pin['bytes']) is int and 0 <= pin['bytes'] <= OBJECT_LIMIT
        path = checked_file(repo, pin['path'])
        data = path.read_bytes()
        assert len(data) == pin['bytes'] and digest(data) == pin['sha256']
        previous = watched.get(path)
        assert previous is None or previous == (pin['sha256'], pin['bytes'])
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

    spec = caller['selected_hosted_dual_copy']
    helper_raw = public(spec['helper'])
    assert digest(Path(__file__).read_bytes()) == digest(helper_raw)
    plan_raw = public(spec['plan'])
    plan = json.loads(plan_raw)
    assert plan['schema'] == 'p196.selective-hosted-dual2-copy-plan.v1'
    assert plan['status'] == 'BOUND_FOR_FRESH_COPY_ONLY_NATIVE'
    assert plan['module_order'] == FIXED['selected_modules']
    assert plan['original_run'] == FIXED['original_run']
    assert plan['original_receipt'] == FIXED['original_receipt']
    assert plan['copy_operation_id'] == 'reviewed-remaining28-generic-seventeen-obstruction-source03-control02-dual2-copy01'
    assert plan['native_guard'] and plan['independent_controls_peer']
    assert isinstance(plan['current_basis_context'], dict)
    assert isinstance(plan['final_selected_context'], dict)
    assert caller['accepted_context'] == plan['final_selected_context']
    assert plan['new_original_requests'] == plan['proof_calls'] == 0
    for key, fixed in FIXED['pins'].items():
        pin = plan[key]
        assert {k: pin[k] for k in ('blob', 'sha256', 'bytes')} == fixed
    for key in ('expected_compiler_sha256', 'expected_checker_sha256', 'checker_source_commit'):
        expected_key = {'expected_compiler_sha256': 'compiler_sha256',
                        'expected_checker_sha256': 'checker_sha256',
                        'checker_source_commit': 'checker_commit'}[key]
        assert caller[key] == FIXED[expected_key]
    assert caller['publication_helper'] == plan['publication_helper']
    original_basis = json.loads(public(plan['original_basis']))
    ctx = json.loads(public(plan['reference_context']))
    current = json.loads(public(plan['current_basis_context']))
    merged = json.loads(public(plan['final_selected_context']))
    compatibility = json.loads(public(plan['dependency_compatibility']))
    group = json.loads(public(plan['group']))
    original_full = json.loads(public(plan['full']))
    original_byte = json.loads(public(plan['byte']))
    original_handoff = json.loads(public(plan['handoff']))
    assert (original_basis['module_count'], original_basis['file_count']) == (356, 892)
    assert len(original_basis['modules']) == 356 and len(original_basis['files']) == 892
    assert (ctx['module_count'], ctx['file_count']) == (358, 896)
    assert len(ctx['modules']) == 358 and len(ctx['files']) == 896
    assert set(ctx['modules']) == set(original_basis['modules']) | ADDED
    assert not ADDED & set(original_basis['modules'])
    assert not ADDED & set(current['modules'])
    for module, row in original_basis['modules'].items():
        assert ctx['modules'][module] == row
    expected_reference_files = dict(original_basis['files'])
    for name, pin in original_basis['files'].items():
        assert ctx['files'][name] == pin
    for module in FIXED['selected_modules']:
        row = ctx['modules'][module]
        for kind in ('source', 'object'):
            name = row[kind]
            assert name not in expected_reference_files
            expected_reference_files[name] = {'sha256': row[kind+'_sha256'], 'bytes': row[kind+'_bytes']}
    assert ctx['files'] == expected_reference_files
    assert group['modules'] == group['original_target_order'] == FIXED['selected_modules']
    assert group['original_completed_targets'] == FIXED['selected_modules']
    assert group['original_master_status'] == 'passed'
    assert group['original_output'] == FIXED['original_output']
    assert group['original_source_commit'] == FIXED['original_run']['head']
    assert group['original_receipt_commit'] == FIXED['original_receipt']
    assert group['original_dependency_count'] == 356
    assert group['unaccepted_targets'] == group['blocked_targets'] == []
    assert group['failed_target'] is None and group['original_object_acquisitions_closed'] is True
    assert original_full['status'] == 'PASS_ORIGINAL_TWO_TARGET_EIGHT_ENDPOINTS_COPY_READY'
    assert original_full['completed_targets'] == FIXED['selected_modules']
    assert original_full['failed_targets'] == original_full['blocked_targets'] == []
    assert original_full['accepted_endpoint_audits'] == 8
    assert original_byte['status'] == 'PASS_ORIGINAL_TWO_TARGET_BYTES_CLOSED'
    assert original_byte['all_budgets_closed'] is True
    assert original_byte['accepted_targets'] == FIXED['selected_modules']
    assert (original_byte['original_log_requests'], original_byte['original_carrier_requests'],
            original_byte['original_decode_invocations']) == (1, 2, 2)
    assert original_byte['old_objects_acquired'] == original_byte['old_objects_decoded'] == 0
    assert original_byte['intake_compiler_calls'] == original_byte['intake_replay_calls'] == 0
    assert original_byte['intake_query_calls'] == 0
    assert original_handoff['run'] == FIXED['original_run']
    assert original_handoff['receipt_commit'] == FIXED['original_receipt']
    for doc in (original_full, original_byte):
        assert doc['run_id'] == FIXED['original_run']['id']
        assert doc['job_id'] == FIXED['original_run']['job_id'] and doc['run_attempt'] == 1
        assert doc['source_commit'] == FIXED['original_run']['head']
        assert doc['receipt_commit'] == FIXED['original_receipt']
    master_raw = public(group['records']['strict-object-verification.json'])
    master = json.loads(master_raw)
    assert master['modules'] == original_basis['modules']
    assert master['completed_targets'] == FIXED['selected_modules']
    assert master['target_order'] == FIXED['selected_modules']
    assert master['status'] == 'passed'
    assert master['manifest_sha256'] == group['records']['source_pins.json']['sha256']
    assert len(original_byte['entries']) == 2
    for index, module in enumerate(FIXED['selected_modules']):
        row, actual, receipt = ctx['modules'][module], master['targets'][module], original_byte['entries'][index]
        assert receipt['index'] == index and receipt['module'] == module and receipt['status'] == 'PASS'
        assert receipt['original_carrier_requests'] == receipt['original_decode_invocations'] == 1
        assert receipt['old_object_acquisition'] == receipt['proof_calls'] == 0
        assert receipt['object'] == {'sha256': row['object_sha256'], 'bytes': row['object_bytes']}
        assert receipt['carrier'] == group['pairs'][module]['encoded_object']
        assert actual['source_sha256'] == row['source_sha256']
        assert actual['object_sha256'] == row['object_sha256']
    pending, closure, core = list(FIXED['selected_modules']), set(), set()
    while pending:
        module = pending.pop()
        assert module in ctx['modules']
        for imported in ctx['modules'][module]['imports']:
            if not imported.startswith('P196.'):
                core.add(imported)
                continue
            assert imported in ctx['modules']
            if imported not in ADDED and imported not in closure:
                closure.add(imported)
                pending.append(imported)
            elif imported in ADDED and imported != module and imported not in pending:
                if FIXED['selected_modules'].index(imported) >= FIXED['selected_modules'].index(module):
                    raise AssertionError('Selected dependency order is not topological')
    assert len(closure) == FIXED['dependency_count'] == 120
    assert sorted(closure) == compatibility['dependency_order']
    assert compatibility['selected_modules'] == FIXED['selected_modules']
    assert compatibility['dependency_count'] == 120
    assert set(compatibility['modules']) == closure
    assert sorted(core) == compatibility['core_imports']
    dependency_files = {}
    for module in sorted(closure):
        row = original_basis['modules'][module]
        assert row == ctx['modules'][module] == current['modules'][module] == compatibility['modules'][module]
        for kind in ('source', 'object'):
            name = row[kind]
            pin = original_basis['files'][name]
            assert pin == ctx['files'][name] == current['files'][name] == compatibility['files'][name]
            assert pin['sha256'] == row[kind+'_sha256']
            actual_path = checked_file(payload, name)
            raw = actual_path.read_bytes()
            assert len(raw) <= OBJECT_LIMIT and digest(raw) == pin['sha256']
            assert pin.get('bytes') is None or len(raw) == pin['bytes']
            if row.get(kind+'_bytes') is not None:
                assert len(raw) == row[kind+'_bytes']
            watched[actual_path] = (digest(raw), len(raw))
            dependency_files[name] = pin
    assert compatibility['files'] == dependency_files and len(dependency_files) == 240
    expected_modules, expected_files = dict(current['modules']), dict(current['files'])
    for module in FIXED['selected_modules']:
        row = ctx['modules'][module]
        assert module not in expected_modules
        expected_modules[module] = row
        for kind in ('source', 'object'):
            name = row[kind]
            assert name not in expected_files
            assert not (payload / name).exists() and not (payload / name).is_symlink()
            expected_files[name] = ctx['files'][name]
    assert set(merged) == set(current) | {'selected_hosted_dual_addition'}
    assert merged['modules'] == expected_modules
    assert merged['files'] == expected_files
    assert merged['module_count'] == len(expected_modules)
    assert merged['file_count'] == len(expected_files)
    assert caller['modules'] == expected_modules
    for key, value in current.items():
        if key not in ('modules', 'files', 'module_count', 'file_count'):
            assert merged[key] == value
    assert merged['selected_hosted_dual_addition'] == {
        'group': plan['group'], 'reference_context': plan['reference_context'],
        'original_basis': plan['original_basis'], 'dependency_compatibility': plan['dependency_compatibility'],
        'selected_modules': FIXED['selected_modules'], 'whole_context_union': False,
        'original_records_rebound': False, 'compiler_calls': 0, 'replay_calls': 0
    }
    original_root = Path(group['original_output'])
    assert not original_root.exists() and not original_root.is_symlink()
    publisher_raw = public(plan['publication_helper'])
    assert digest(publisher_raw) == FIXED['pins']['publication_helper']['sha256']
    publisher = runpy.run_path(str(repo / plan['publication_helper']['path']),
                              run_name='unchanged_selected_hosted_accepted_validator')
    c = dict(caller)
    c['accepted_after322_groups'] = [group]
    entered = {
        'schema': 'p196.selected-hosted-dual2-copy-guard.v1', 'status': 'COPY_ENTERED_NO_RETRY',
        'operation_id': plan['copy_operation_id'], 'plan_sha256': digest(plan_raw),
        'current_basis': plan['current_basis_context'], 'selected': FIXED['selected_modules'],
        'original_source_commit': FIXED['original_run']['head'],
        'original_receipt_commit': FIXED['original_receipt'],
        'original_provider_requests': 0, 'proof_calls': 0
    }
    write_new_json(out, 'selected-hosted-dual2-copy-entered.json', entered)
    try:
        recovered, original_contexts = validate_and_copy_original(
            c, repo, payload, out, base_recovery, ctx, public, put, hardlink, publisher)

        def unchanged():
            for original_input in original_contexts:
                original_input.unchanged()
            for path, (expected, size) in watched.items():
                assert path.is_file() and not path.is_symlink()
                raw = path.read_bytes()
                assert len(raw) == size and digest(raw) == expected
            for module in FIXED['selected_modules']:
                row = ctx['modules'][module]
                for kind in ('source', 'object'):
                    path = checked_file(payload, row[kind])
                    raw = path.read_bytes()
                    assert len(raw) == row[kind+'_bytes'] and digest(raw) == row[kind+'_sha256']

        unchanged()
        result = {
            'schema': 'p196.selected-hosted-dual2-copy-result.v1',
            'status': 'TWO_ACCEPTED_HOSTED_PAIRS_COPIED_NO_PROOF_CALLS',
            'plan_sha256': digest(plan_raw), 'original_group': plan['group'],
            'original_reference_context': plan['reference_context'],
            'original_basis_context': plan['original_basis'],
            'current_basis_context': plan['current_basis_context'],
            'final_selected_context': plan['final_selected_context'],
            'exact_dependency_count': 120, 'whole_reference_context_restored': False,
            'selected_modules': FIXED['selected_modules'], 'pairs': recovered,
            'saved_selected_carriers_decoded': 2, 'original_provider_requests': 0,
            'original_logs_requested': 0, 'original_objects_acquired': 0,
            'compiler_calls': 0, 'replay_calls': 0, 'audit_calls': 0,
            'unchanged_cloud_validator_sha256': FIXED['validator_sha256'],
            'original_records_rebound': False, 'local_original_qualifications_preserved': True,
            'all_copy_slots_closed': True
        }
        write_new_json(out, 'selected-hosted-dual2-copy-result.json', result)
        return result, unchanged
    except BaseException as error:
        failure = {
            'schema': 'p196.selected-hosted-dual2-copy-result.v1', 'status': 'COPY_FAILED_CLOSED_NO_RETRY',
            'plan_sha256': digest(plan_raw), 'selected_modules': FIXED['selected_modules'],
            'original_provider_requests': 0, 'proof_calls': 0,
            'error_type': type(error).__name__, 'error': str(error)[:4096],
            'partial_files_preserved': True, 'retry_permitted': False
        }
        write_new_json(out, 'selected-hosted-dual2-copy-failure.json', failure)
        raise
