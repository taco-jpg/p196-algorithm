#!/usr/bin/env python3
"""Compile new leaves in order; never rebuild or replay established imports."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time, traceback, zipfile
import urllib.request, urllib.error, urllib.parse
import runpy
REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_free_inlets_projection'
MANIFEST = DIR / 'source_pins.json'
BASE_PINS_SHA = '71bc134d455e91cf9077a48503d01c9d176a8b69fbc52407f981bdb9502ea064'
BASE_ZIP_SHA = '50e7544f928e9f3213806897c73702b6a66afb7cb9d87690c86866a4c40287cc'
TARGET_SOURCE_PINS = {
    'P196.UniformSixRelaxationProbe.EvenEightSixteenFreeInlets': 'c307920f7dc0246e09af04c4d08642893a2ad485eb96a72b4be8b0644f612952',
    'P196.UniformSixRelaxationProbe.FiniteNewMaskProjection': 'bece421ac9f9c7ecea33f4660bec7a4caa1d32c975a234826d81cd3856c2f61a',
    'P196.UniformSixRelaxationProbe.EvenEightSixteenLastInlet': 'bf378859411c4a64f903346cb2055b389f58563f1862e31b73e933dd2b20f08d',
}
TARGET_ENDPOINTS = {
    'P196.UniformSixRelaxationProbe.EvenEightSixteenFreeInlets': ["no_high_third_any_first","first228_no_high_third_any_first","next_bounds_first_and_third_free","first228_next_bounds_first_and_third_free","coefficient_prefix_next_bounds","first228_coefficient_prefix_next_bounds"],
    'P196.UniformSixRelaxationProbe.FiniteNewMaskProjection': ["fields_gap_mask","first228_gap_mask","fields_interval_mask","first228_interval_mask","fields_both_masks","first228_both_masks","fields_no_forbidden_window","first228_no_forbidden_window"],
    'P196.UniformSixRelaxationProbe.EvenEightSixteenLastInlet': ["coefficient_prefix_high_last_bounds","first228_coefficient_prefix_high_last_bounds","coefficient_prefix_binary_last_bounds","first228_coefficient_prefix_binary_last_bounds"],
}

FIELDS_MODULE = 'P196.SpatialFourRigidity.PeriodFree.Fields'
FIELDS_SOURCE_SHA = '6fb60195c69948e456badd9bfccea137f2ed391caa892888e7471d5a4612c3f2'
FIELDS_OBJECT_SHA = '93fb610e6e0faaceac528cf118580880dec1903618c56d57176ff646f4f614c6'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''): h.update(block)
    return h.hexdigest()

def utc(): return datetime.datetime.now(datetime.timezone.utc).isoformat()

def atomic(path, value):
    path = Path(path); path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + '.tmp')
    temp.write_text(json.dumps(value, indent=2) + '\n'); temp.replace(path)

def query(args, cwd=REPO): return subprocess.check_output(args, cwd=cwd, text=True).strip()

def imports(source):
    # Every frozen source in this gate uses ordinary single-line headers.
    return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', source.decode('utf-8'), re.M)

def run(name, args, out, env, cwd, wall=1210):
    cpu = min(os.sched_getaffinity(0)); log = out / (name + '.log')
    def limits():
        os.sched_setaffinity(0, {cpu})
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
        resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    prior = resource.getrusage(resource.RUSAGE_CHILDREN); start = time.monotonic(); timed_out = False
    with log.open('w') as stream:
        child = subprocess.Popen(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                 preexec_fn=limits, start_new_session=True)
        try: child.wait(timeout=wall)
        except subprocess.TimeoutExpired:
            timed_out = True; os.killpg(child.pid, signal.SIGKILL); child.wait()
        finally:
            if child.poll() is None: os.killpg(child.pid, signal.SIGKILL); child.wait()
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    result = {'name': name, 'command': args, 'cwd': str(cwd), 'exit_code': child.returncode,
              'wall_timeout': timed_out, 'seconds': time.monotonic() - start,
              'cpu_user_seconds': usage.ru_utime - prior.ru_utime,
              'cpu_system_seconds': usage.ru_stime - prior.ru_stime,
              'max_child_rss_so_far_kib': usage.ru_maxrss, 'cpu_affinity': [cpu],
              'cpu_limit_seconds': 1200, 'wall_limit_seconds': wall,
              'address_space_limit_bytes': 8 * 1024**3, 'LEAN_NUM_THREADS': env['LEAN_NUM_THREADS'],
              'LEAN_PATH': env.get('LEAN_PATH'), 'log': str(log), 'log_sha256': sha(log),
              'status': 'passed' if child.returncode == 0 and not timed_out else 'failed'}
    atomic(out / (name + '.json'), result); print(json.dumps(result), flush=True)
    if result['status'] != 'passed': print(log.read_text()[-20000:], flush=True)
    return result

def audit_axioms(text, endpoints):
    found = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        if name in endpoints:
            assert name not in found, ('Duplicated endpoint audit', name)
            found[name] = [a.strip() for a in body.split(',') if a.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        if name in endpoints:
            assert name not in found, ('Duplicated endpoint audit', name)
            found[name] = []
    assert set(found) == set(endpoints), ('Missing endpoint audit', found, endpoints)
    assert all(set(value) <= ALLOWED_AXIOMS for value in found.values())
    return found

def validate_plan(c, read_bytes):
    modules, targets = c['modules'], c['targets']
    assert len(modules) == c['verified_dependency_count'] == 146
    assert [r['artifact_id'] for r in c['artifact_recovery']] == [17758566087, 17762538196]
    assert [r['module'] for r in c['artifact_recovery']] == [
        'P196.SpatialFourRigidity.PeriodFree.Physical', 'P196.UniformSixRelaxationProbe.First228Fields']
    assert [k for k, v in c['files'].items() if v.get('bytes') is None] == [
        'lib/P196/SpatialFourRigidity/PeriodFree/Physical.olean',
        'lib/P196/UniformSixRelaxationProbe/StationaryTripleCycle.olean']
    assert len(targets) == 3 and not set(modules) & set(targets)
    assert c['target_order'] == list(TARGET_SOURCE_PINS)
    assert set(targets) == set(TARGET_SOURCE_PINS)
    assert modules[FIELDS_MODULE]['source_sha256'] == FIELDS_SOURCE_SHA
    assert modules[FIELDS_MODULE]['object_sha256'] == FIELDS_OBJECT_SHA
    ready = set(modules)
    for name, binding in modules.items():
        rel = Path(*name.split('.'))
        assert binding['source'] == 'sources/' + rel.with_suffix('.lean').as_posix()
        assert binding['object'] == 'lib/' + rel.with_suffix('.olean').as_posix()
        assert binding['new_compilation'] is False
        assert imports(read_bytes(binding['source'])) == binding['imports'], ('Import header mismatch', name)
        assert all(dep in modules for dep in binding['imports'] if dep.startswith('P196.'))
        assert c['files'][binding['source']]['sha256'] == binding['source_sha256']
        assert c['files'][binding['object']]['sha256'] == binding['object_sha256']
    for name in c['target_order']:
        binding = targets[name]; rel = Path(*name.split('.'))
        assert binding['source'] == 'sources/' + rel.with_suffix('.lean').as_posix()
        assert binding['object'] == 'lib/' + rel.with_suffix('.olean').as_posix()
        assert binding['source_sha256'] == TARGET_SOURCE_PINS[name]
        assert c['files'][binding['source']]['sha256'] == TARGET_SOURCE_PINS[name]
        assert binding['object'] not in c['files'] and binding['new_compilation'] is True
        assert imports(read_bytes(binding['source'])) == binding['imports']
        assert all(dep in ready for dep in binding['imports'] if dep.startswith('P196.')), ('Unverified or future import', name)
        expected = [name.removeprefix('P196.') + '.' + endpoint for endpoint in TARGET_ENDPOINTS[name]]
        assert binding['endpoints'] == expected
        assert not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b', read_bytes(binding['source']))
        ready.add(name)
    reached = set()
    def visit(name):
        if not name.startswith('P196.') or name in reached: return
        if name in targets:
            for dependency in targets[name]['imports']: visit(dependency)
            return
        assert name in modules
        reached.add(name)
        for dependency in modules[name]['imports']: visit(dependency)
    for binding in targets.values():
        for dependency in binding['imports']: visit(dependency)
    assert sorted(reached) == c['target_reachable_project_dependencies']
    assert len(reached) == c['target_reachable_project_dependency_count'] == 126

def download_pinned_artifact(spec, destination):
    assert not destination.exists(), 'Never overwrite an artifact-recovery attempt'
    url = 'https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/' + str(spec['artifact_id']) + '/zip'
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, headers, newurl):
            return None
    request = urllib.request.Request(url, headers={
        'Authorization': 'Bearer ' + os.environ['GH_TOKEN'],
        'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28'})
    try:
        response = urllib.request.build_opener(NoRedirect()).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if error.code not in (301, 302, 303, 307, 308): raise
        location = urllib.parse.urljoin(url, error.headers['Location'])
        assert urllib.parse.urlparse(location).scheme == 'https', 'Non-HTTPS artifact redirect'
        # No credential is included in the redirected request.
        response = urllib.request.urlopen(urllib.request.Request(location), timeout=60)
    total = 0
    with response, destination.open('xb') as stream:
        while True:
            block = response.read(1024 * 1024)
            if not block: break
            total += len(block)
            assert total <= spec['zip_bytes'], 'Artifact exceeds its accepted byte count'
            stream.write(block)
    assert total == spec['zip_bytes'] and sha(destination) == spec['zip_sha256']

def check_recovery_evidence(c, out):
    transport = out.parent / (out.name + '-transport')
    for spec in c['artifact_recovery']:
        archive = transport / ('accepted-' + str(spec['artifact_id']) + '.zip')
        assert archive.stat().st_size == spec['zip_bytes'] and sha(archive) == spec['zip_sha256']
        directory = out / 'accepted-evidence' / str(spec['artifact_id'])
        for member, binding in spec['evidence'].items():
            path = directory / member
            assert path.is_file() and not path.is_symlink() and sha(path) == binding['sha256']
            assert binding.get('bytes') is None or path.stat().st_size == binding['bytes']

def recover_artifact_pairs(c, out, payload, transport, seen):
    receipt = out / 'artifact-recovery.json'
    result = {'status': 'running', 'dependency_compilation': False,
              'dependency_replay_repeated': False, 'artifacts': []}
    atomic(receipt, result)
    for spec in c['artifact_recovery']:
        path = transport / ('accepted-' + str(spec['artifact_id']) + '.zip')
        row = {'status': 'downloading', 'artifact_id': spec['artifact_id'],
               'run_id': spec['run_id'], 'module': spec['module'],
               'expected_zip_sha256': spec['zip_sha256']}
        result['artifacts'].append(row); atomic(receipt, result)
        try:
            download_pinned_artifact(spec, path)
            evidence_dir = out / 'accepted-evidence' / str(spec['artifact_id'])
            evidence_dir.mkdir(parents=True, exist_ok=False)
            with zipfile.ZipFile(path) as archive:
                names = archive.namelist()
                assert len(names) == len(set(names)), 'Duplicate accepted artifact member'
                for member, binding in spec['evidence'].items():
                    assert not PurePosixPath(member).is_absolute() and '..' not in PurePosixPath(member).parts
                    data = archive.read(member)
                    assert hashlib.sha256(data).hexdigest() == binding['sha256']
                    assert binding.get('bytes') is None or len(data) == binding['bytes']
                    dest = evidence_dir / member; dest.write_bytes(data); dest.chmod(0o444)
                original = json.loads((evidence_dir / 'source_pins.json').read_text())
                raw = json.loads((evidence_dir / 'strict-object-verification.json').read_text())
                target = json.loads((evidence_dir / ('target-' + str(spec['target_index']) + '.json')).read_text())
                assert raw['status'] == 'passed' and target == raw['targets'][spec['module']]
                assert target['status'] == 'passed' and target['stage'] == 'complete'
                assert target['module'] == spec['module']
                assert target['source_sha256'] == spec['source_sha256']
                assert target['object_sha256'] == spec['object_sha256']
                assert target['source_unchanged'] and target['object_unchanged']
                assert target['strict_object_and_replayed_object_identical']
                assert raw['compiler_sha256'] == COMPILER_SHA
                assert raw['checker_sha256'] == CHECKER_SHA and raw['checker_commit'] == CHECKER_COMMIT
                assert len(original['modules']) == 128
                for name, binding in original['modules'].items():
                    assert c['modules'][name] == binding, ('Accepted context changed', name)
                old_target = original['targets'][spec['module']]
                assert old_target['source'] == spec['source'] and old_target['object'] == spec['object']
                assert old_target['source_sha256'] == spec['source_sha256']
                assert old_target['imports'] == spec['imports']
                for kind in ('build', 'replay', 'endpoint_audit'):
                    action = target[kind]
                    assert action['status'] == 'passed' and action['exit_code'] == 0 and not action['wall_timeout']
                    assert spec['evidence'][action['name'] + '.log']['sha256'] == action['log_sha256']
                for kind in ('build', 'endpoint_audit'):
                    text = (evidence_dir / (target[kind]['name'] + '.log')).read_text()
                    assert audit_axioms(text, target['endpoints']) == target['axioms']
                sizes = {}
                for kind in ('source', 'object'):
                    member = spec[kind]; data = archive.read('payload/' + member)
                    expected = c['restored_files'][member]
                    assert hashlib.sha256(data).hexdigest() == expected['sha256']
                    assert expected['bytes'] is None or len(data) == expected['bytes']
                    dest = payload / member
                    if member in seen:
                        assert kind == 'source', 'Unexpected pre-existing recovered object'
                        assert dest.read_bytes() == data, 'Source overlap must be byte identical'
                    else:
                        assert not dest.exists()
                        dest.parent.mkdir(parents=True, exist_ok=True)
                        dest.write_bytes(data); dest.chmod(0o444); seen.add(member)
                    sizes[member] = len(data)
                assert imports((payload / spec['source']).read_bytes()) == spec['imports']
            row.update(status='passed', zip_sha256=sha(path), zip_bytes=path.stat().st_size,
                       restored_actual_byte_counts=sizes, original_source_object_receipts_preserved=True,
                       evidence_path=str(evidence_dir), dependency_compilation=False,
                       dependency_replay_repeated=False)
        except BaseException as error:
            row.update(status='failed', error=repr(error))
            if path.exists():
                row.update(retained_archive_bytes=path.stat().st_size, retained_archive_sha256=sha(path))
            result['status'] = 'failed'
            raise
        finally:
            atomic(receipt, result)
    result['status'] = 'passed'; atomic(receipt, result)

def unpack_archive(path, expected, destination, seen):
    assert sha(path) == expected['sha256'] and path.stat().st_size == expected['bytes']
    with zipfile.ZipFile(path) as archive:
        infos = archive.infolist()
        assert len(infos) == len({item.filename for item in infos})
        assert {item.filename for item in infos} == set(expected['files'])
        for info in infos:
            relative = PurePosixPath(info.filename)
            assert not relative.is_absolute() and '..' not in relative.parts
            assert stat.S_ISREG(info.external_attr >> 16)
            assert info.filename not in seen, ('Archive collision', info.filename)
            data = archive.read(info); binding = expected['files'][info.filename]
            assert len(data) == binding['bytes'] and hashlib.sha256(data).hexdigest() == binding['sha256']
            target = destination.joinpath(*relative.parts); target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data); target.chmod(0o444); seen.add(info.filename)

def stage_payload(c, out):
    # Keep the reconstructed unchanged base ZIP outside the uploaded output
    # tree; its original split Git blobs remain the portable base evidence.
    base_pins = REPO / c['base']['pins_path']
    assert sha(base_pins) == c['base']['pins_sha256'] == BASE_PINS_SHA
    old = json.loads(base_pins.read_text())
    assert c['base']['sha256'] == old['payload_sha256'] == BASE_ZIP_SHA
    assert c['base']['files'] == old['files'] and c['base']['parts'] == old['payload_parts']
    assert len(old['modules']) == 116
    for name, binding in old['modules'].items():
        assert c['modules'][name] == binding, ('Established base binding changed', name)
    transport = out.parent / (out.name + '-transport'); assert not transport.exists(); transport.mkdir()
    base_zip = transport / 'base_payload.zip'
    with base_zip.open('wb') as merged:
        for part in c['base']['parts']:
            source = REPO / part['path']
            assert merged.tell() == part['offset']
            assert source.stat().st_size == part['bytes'] and sha(source) == part['sha256']
            with source.open('rb') as stream:
                for block in iter(lambda: stream.read(1024 * 1024), b''): merged.write(block)
    delta_zip = REPO / c['delta']['path']
    payload = out / 'payload'; assert not payload.exists(); payload.mkdir(); seen = set()
    unpack_archive(base_zip, c['base'], payload, seen)
    unpack_archive(delta_zip, c['delta'], payload, seen)
    assert len(c['new_sources']) == 1
    assert set(c['new_sources']) == {row['source'] for row in c['targets'].values()}
    for member, binding in c['new_sources'].items():
        relative = PurePosixPath(member)
        assert not relative.is_absolute() and '..' not in relative.parts and member not in seen
        selected = [row for row in c['targets'].values() if row['source'] == member]
        assert len(selected) == 1
        assert binding['public_source_path'] == selected[0]['public_source_path']
        assert binding['sha256'] == selected[0]['source_sha256']
        data = (REPO / binding['public_source_path']).read_bytes()
        assert len(data) == binding['bytes'] and hashlib.sha256(data).hexdigest() == binding['sha256']
        target = payload.joinpath(*relative.parts)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data); target.chmod(0o444); seen.add(member)
    recover_artifact_pairs(c, out, payload, transport, seen)
    assert set(c['files']) == seen
    extra_files = {member: {'sha256': row['sha256'], 'bytes': row['bytes']}
                   for member, row in c['new_sources'].items()}
    expected_files = dict(c['base']['files'], **c['delta']['files'], **extra_files)
    for member, binding in c['restored_files'].items():
        if member in expected_files:
            assert expected_files[member] == binding, 'Recovered source overlaps a different input'
        expected_files[member] = binding
    assert c['files'] == expected_files
    atomic(out / 'transport.json', {'status': 'passed', 'base_zip_sha256': sha(base_zip),
        'base_parts': c['base']['parts'], 'base_pins_sha256': sha(base_pins),
        'delta_zip_sha256': sha(delta_zip), 'all_extracted_files': len(seen),
        'established_base_bindings_preserved': 116})
    return payload, base_zip, delta_zip

def verify_input_files(c, payload, generated):
    for member, binding in c['files'].items():
        path = payload / member
        assert path.is_file() and not path.is_symlink()
        assert (binding['bytes'] is None or path.stat().st_size == binding['bytes']) and sha(path) == binding['sha256'], ('Input bytes changed', member)
    for name, binding in c['targets'].items():
        obj = payload / binding['object']
        if name in generated:
            assert obj.is_file() and sha(obj) == generated[name], ('Target object changed', name)
        else: assert not obj.exists(), ('Unexpected pre-existing target', name)
    expected = {binding['object'] for binding in c['modules'].values()}
    expected.update(c['targets'][name]['object'] for name in generated)
    actual = {p.relative_to(payload).as_posix() for p in (payload / 'lib').rglob('*.olean')}
    assert actual == expected, ('Unexpected object import roots', actual ^ expected)

def run_targets(c, out, payload, compiler, checker, env, receipt, record, generated, check_inputs, execute=run):
    completed = []
    for index, name in enumerate(c['target_order']):
        check_inputs()
        assert completed == c['target_order'][:index]
        assert all(record['targets'][previous]['status'] == 'passed' for previous in completed)
        binding = c['targets'][name]
        assert all(dep in c['modules'] or dep in completed for dep in binding['imports'] if dep.startswith('P196.'))
        source, obj = payload / binding['source'], payload / binding['object']; obj.parent.mkdir(parents=True, exist_ok=True)
        target_receipt = out / ('target-' + str(index) + '.json')
        target = {'status': 'building', 'stage': 'strict_compile', 'module': name,
                  'source': str(source), 'source_sha256': binding['source_sha256'], 'object': str(obj),
                  'endpoints': binding['endpoints'], 'completed_predecessors': list(completed),
                  'predecessor_objects': {previous: generated[previous] for previous in completed}, 'started_utc': utc()}
        record['targets'][name] = target
        def save():
            atomic(target_receipt, target); atomic(receipt, record)
        save()
        try:
            action = execute('strict-build-' + str(index), [str(compiler), '-j1', '-DwarningAsError=true', '-o', str(obj), str(source)], out, env, payload / 'sources')
            record['actions'].append(action); target['build'] = action
            if obj.exists(): target['object_sha256'] = sha(obj)
            save()
            assert action['status'] == 'passed' and action['exit_code'] == 0, ('Strict compilation failed', name)
            assert obj.is_file() and obj.stat().st_size > 0
            generated[name] = sha(obj); obj.chmod(0o444); target['object_sha256'] = generated[name]
            target['build_axioms'] = audit_axioms(Path(action['log']).read_text(), binding['endpoints'])
            target.update(status='strict_build_pass_replay_pending', stage='official_same_object_replay')
            check_inputs(); save()
            action = execute('official-same-object-replay-' + str(index), [str(checker), name], out, env, payload / 'sources')
            record['actions'].append(action); target['replay'] = action
            target['object_unchanged_after_replay'] = sha(obj) == generated[name]; save()
            assert action['status'] == 'passed' and action['exit_code'] == 0, ('Official replay failed', name)
            check_inputs()
            target.update(status='strict_build_and_replay_pass_audit_pending', stage='imported_endpoint_audit')
            audit = out / ('AuditTarget' + str(index) + '.lean')
            audit.write_text('import ' + name + '\n' + ''.join('#print axioms ' + e + '\n' for e in binding['endpoints']))
            target['audit_source_sha256'] = sha(audit); save()
            action = execute('audit-imported-endpoints-' + str(index), [str(compiler), '-j1', '-DwarningAsError=true', str(audit)], out, env, payload / 'sources')
            record['actions'].append(action); target['endpoint_audit'] = action; save()
            assert action['status'] == 'passed' and action['exit_code'] == 0, ('Endpoint audit failed', name)
            target['axioms'] = audit_axioms(Path(action['log']).read_text(), binding['endpoints'])
            assert target['axioms'] == target['build_axioms'] and sha(audit) == target['audit_source_sha256']
            check_inputs()
            target.update(status='passed', stage='complete', source_unchanged=True, object_unchanged=True,
                          strict_object_and_replayed_object_identical=True, completed_utc=utc())
            completed.append(name); record['completed_targets'] = list(completed)
        except BaseException as error:
            target.update(status='failed', error=repr(error), completed_utc=utc())
            record['blocked_targets'] = c['target_order'][index + 1:]
            raise
        finally: save()

def portable_helper(c):
    path = DIR / 'accepted_portable.py'
    assert sha(path) == c['accepted_portable']['controller_sha256']
    return runpy.run_path(str(path))

def accepted_six_helper(c):
    path = DIR / 'accepted_six.py'
    assert sha(path) == c['accepted_six']['controller_sha256']
    return runpy.run_path(str(path))

def accepted_stationary_helper(c):
    path = DIR / 'accepted_stationary.py'
    assert sha(path) == c['accepted_stationary']['controller_sha256']
    return runpy.run_path(str(path))

def accepted_literal_helper(c):
    path = DIR / 'accepted_literal.py'
    assert sha(path) == c['accepted_literal']['controller_sha256']
    return runpy.run_path(str(path))

def stage_complete_payload(c, out):
    helper = portable_helper(c)
    recent = accepted_six_helper(c)
    return accepted_literal_helper(c)['stage'](c, out, helper, recent, accepted_stationary_helper(c), stage_payload, download_pinned_artifact, sha, audit_axioms)

def check_portable_evidence(c, out):
    helper = portable_helper(c)
    accepted_literal_helper(c)['check_files'](c, out, helper, accepted_six_helper(c), accepted_stationary_helper(c), sha)

def main():
    out = Path(sys.argv[1]).resolve(); expected_manifest = sys.argv[2]; out.mkdir(parents=True, exist_ok=True)
    receipt = out / 'strict-object-verification.json'; assert not receipt.exists(), 'Never overwrite a previous attempt'
    record = {'status': 'running', 'started_utc': utc(), 'actions': [], 'targets': {}, 'completed_targets': [],
              'source_commit': os.environ.get('GITHUB_SHA'), 'branch': os.environ.get('GITHUB_REF_NAME'),
              'dependency_compilation': False, 'dependency_replays_repeated': False, 'old_receipts_rebound': False}
    atomic(receipt, record)
    try:
        assert sha(MANIFEST) == expected_manifest; c = json.loads(MANIFEST.read_text())
        assert c['status'] == 'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT'
        assert c['branch'] == os.environ['GITHUB_REF_NAME'] and c['controller_sha256'] == sha(__file__)
        assert c['expected_compiler_sha256'] == COMPILER_SHA and c['expected_checker_sha256'] == CHECKER_SHA
        assert c['checker_source_commit'] == CHECKER_COMMIT
        assert c['dependency_compilation_permitted'] is False and c['dependency_replay_repeated'] is False
        assert query(['git', 'rev-parse', 'HEAD']) == os.environ['GITHUB_SHA']
        subprocess.run(['git', 'merge-base', '--is-ancestor', c['base']['source_commit'], os.environ['GITHUB_SHA']], cwd=REPO, check=True)
        (out / 'source_pins.json').write_bytes(MANIFEST.read_bytes())
        payload, base_zip, delta_zip = stage_complete_payload(c, out); generated = {}
        validate_plan(c, lambda member: (payload / member).read_bytes())
        def check_inputs():
            assert sha(MANIFEST) == expected_manifest and sha(__file__) == c['controller_sha256']
            assert sha(base_zip) == BASE_ZIP_SHA and sha(delta_zip) == c['delta']['sha256']
            for name, binding in c['targets'].items():
                assert sha(REPO / binding['public_source_path']) == TARGET_SOURCE_PINS[name]
            verify_input_files(c, payload, generated)
            check_recovery_evidence(c, out)
            check_portable_evidence(c, out)
        check_inputs()
        record.update(manifest_sha256=expected_manifest, base_payload_sha256=BASE_ZIP_SHA,
                      delta_payload_sha256=c['delta']['sha256'], modules=c['modules'],
                      target_source_bindings=c['targets'], evidence=c['evidence'],
                      artifact_recovery=json.loads((out / 'artifact-recovery.json').read_text()),
                      accepted_portable_recovery=json.loads((out / 'portable-pair-recovery.json').read_text()),
                      accepted_six_recovery=json.loads((out / 'accepted-six-recovery.json').read_text()),
                      accepted_stationary_recovery=json.loads((out / 'accepted-stationary-recovery.json').read_text()),
                      accepted_literal_recovery=json.loads((out / 'accepted-literal-recovery.json').read_text()),
                      accepted_successor_recovery=json.loads((out / 'accepted-successor-recovery.json').read_text()),
                      accepted_gap_low_one_recovery=json.loads((out / 'accepted-gap-low-one-recovery.json').read_text()),
                      accepted_gap_collector_recovery=json.loads((out / 'accepted-gap-collector-recovery.json').read_text()),
                      interrupted_native_attempts=c['interrupted_native_attempts'],
                      target_reachable_project_dependency_count=c['target_reachable_project_dependency_count'])
        atomic(out / 'preflight.json', {'status': 'passed', 'manifest_sha256': expected_manifest,
            'base_payload_sha256': BASE_ZIP_SHA, 'delta_payload_sha256': c['delta']['sha256'],
            'verified_dependency_count': len(c['modules']), 'input_files': len(c['files']),
            'target_order': c['target_order'], 'source_commit': os.environ['GITHUB_SHA'],
            'complete_initial_closure': True, 'future_imports_rejected': True})
        atomic(receipt, record); env = dict(os.environ, LEAN_NUM_THREADS='1')
        env.pop('GH_TOKEN', None)
        compiler = Path(query(['elan', 'which', 'lean'], REPO / 'lean')); assert sha(compiler) == COMPILER_SHA
        checker_root = REPO / 'lean/.lake/lean4checker'
        if not (checker_root / '.git').exists():
            assert not checker_root.exists(), 'Unexpected nonrepository checker cache'
            checker_root.parent.mkdir(parents=True, exist_ok=True)
            action = run('fetch-official-checker', ['git', 'clone', '--depth', '1', '--branch', 'v4.19.0', 'https://github.com/leanprover/lean4checker', str(checker_root)], out, env, REPO)
            record['actions'].append(action); assert action['status'] == 'passed'
        assert query(['git', 'rev-parse', 'HEAD'], checker_root) == CHECKER_COMMIT
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checker_root, check=True)
        assert query(['git', 'remote', 'get-url', 'origin'], checker_root).removesuffix('.git') == 'https://github.com/leanprover/lean4checker'
        checker = checker_root / '.lake/build/bin/lean4checker'
        if not checker.exists():
            action = run('build-official-checker-only', ['lake', 'build', 'lean4checker'], out, env, checker_root)
            record['actions'].append(action); assert action['status'] == 'passed'
        assert sha(checker) == CHECKER_SHA
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checker_root, check=True)
        env.update(LEAN_PATH=str(payload / 'lib'), LEAN_SYSROOT=str(compiler.parent.parent))
        record.update(compiler=str(compiler), compiler_sha256=sha(compiler), compiler_version=subprocess.check_output([str(compiler), '--version'], cwd=REPO, env=env, text=True).strip(),
                      checker=str(checker), checker_sha256=sha(checker), checker_commit=CHECKER_COMMIT,
                      LEAN_PATH=env['LEAN_PATH'], LEAN_NUM_THREADS='1', single_complete_import_root=True)
        atomic(receipt, record)
        run_targets(c, out, payload, compiler, checker, env, receipt, record, generated, check_inputs)
        assert sha(compiler) == COMPILER_SHA and sha(checker) == CHECKER_SHA
        subprocess.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=checker_root, check=True); check_inputs()
        record.update(status='passed', completed_utc=utc(), all_input_bytes_unchanged=True,
                      strict_objects_and_replayed_objects_identical=True, scope=c['scope'])
    except BaseException as error:
        record.update(status='failed', completed_utc=utc(), error=repr(error), traceback=traceback.format_exc()); raise
    finally: atomic(receipt, record)
    print(json.dumps({'status': record['status'], 'targets': record['completed_targets'], 'receipt_sha256': sha(receipt)}), flush=True)

if __name__ == '__main__': main()
