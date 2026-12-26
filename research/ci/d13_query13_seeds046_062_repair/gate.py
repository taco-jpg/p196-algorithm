#!/usr/bin/env python3
"""Seventeen repaired original seed blocks; all569 accepted pairs are copied only."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time, traceback, zipfile
import urllib.request, urllib.error, urllib.parse
import runpy
REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_query13_seeds046_062_repair'
CONTEXT_SHA = 'c129ff1aeeea5c6b7de535f4bf59c953abae21596b264a235d669fac7e048a88'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
PUBLICATION_HELPER_SHA = 'dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TARGET_SOURCE_PINS = {"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock046":"4af072c7bc7786927afd016d2904ae542c04b39837ec272923617757e0931df2","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock047":"9b331023e04a782ebf09c580241e150a971195ea3e85338268eac572e0cd0abb","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock048":"b4aa8cc8602a02aa2f40a73297b018af87129020dac35a8be57384f6a4de6e74","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock049":"96d39d4148afa8194d0c812e6177dcdca0f2f38c65048dd6ff1b29498dbc6b09","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock050":"30b5f031ea796c84ea58d0f91e58ef2efe33b21fd812e5988c6e36a51d30c6ce","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock051":"e49e4dcf5582a1a93e7574b370f1c13dde96f19a05b094473ae442077b163b91","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock052":"eec43deb1f4196cf9001559971fb7cef7dc6a744014705660851c807f14f4095","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock053":"9da18067cebcd63ce5edf3d69b47d2bed363b2da9cb2af3f8c1c7b8f944998ee","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock054":"06063d6cfe6b8399390b1d09ffcccd44f96eb57e6e940967a8b1d2c276dae79d","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock055":"fb622d76d7b3c4058fe929561c01592c704c47ad4057e408226cb2751ea0aef3","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock056":"f2ad39d17ee08abd9de808e6ecae32e9fc46c689f26df1ffa422fc48f04940e2","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock057":"033732c1779b702a43ba60da2b49b3fd8a643e05c5c160c75236979c5275ab0f","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock058":"0de8b8452cf0d9dca8b476ebf3b44cebedbf92181742f0a03a50322e198afd88","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock059":"2b8a4ac40c0c0c81af2f51233c0b6b58eabe5c191ff6b2b4ef2777cd7ed4b09d","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock060":"541d6110823665b5514305e0287627b00988c34e6850ec5ceceaa9375fbcc90e","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock061":"54ead047d37fbdba7a22d8f436cc8733c885e3a78b1f0b4a3d14fa0523134745","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock062":"522b6e79ae36be2f6251077d476daacb2ca560a53a430c402a19954a430f3ae1"}
TARGET_ENDPOINTS = {"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock046":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block046.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock047":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block047.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock048":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block048.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock049":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block049.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock050":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block050.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock051":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block051.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock052":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block052.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock053":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block053.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock054":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block054.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock055":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block055.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock056":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block056.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock057":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block057.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock058":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block058.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock059":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block059.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock060":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block060.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock061":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block061.certified"],"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock062":["UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block062.certified"]}
TARGET_AUDIT_NAMESPACES = {"P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock046":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block046","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock047":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block047","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock048":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block048","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock049":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block049","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock050":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block050","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock051":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block051","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock052":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block052","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock053":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block053","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock054":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block054","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock055":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block055","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock056":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block056","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock057":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block057","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock058":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block058","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock059":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block059","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock060":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block060","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock061":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block061","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock062":"UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block062"}
LANE_TARGETS = {"seeds046_062":["P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock046","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock047","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock048","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock049","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock050","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock051","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock052","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock053","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock054","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock055","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock056","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock057","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock058","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock059","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock060","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock061","P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock062"]}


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

def validate_plan(c, repo):
    assert c['lane'] in LANE_TARGETS and c['target_order'] == LANE_TARGETS[c['lane']]
    assert set(c['targets']) == set(c['target_order'])
    context_file = repo / c['accepted_context']['path']
    assert sha(context_file) == c['accepted_context']['sha256'] == CONTEXT_SHA
    context = json.loads(context_file.read_text())
    assert c['modules'] == context['modules'] and len(c['modules']) == c['verified_dependency_count'] == 569
    assert c['artifact']['artifact_id'] == 17797994107
    for member, pin in c['public_files'].items():
        rel = PurePosixPath(member)
        assert not rel.is_absolute() and '..' not in rel.parts
        path = repo / member
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == pin['bytes'] and sha(path) == pin['sha256']
    ready = set(c['modules'])
    for module in c['target_order']:
        row = c['targets'][module]; source = repo / row['public_source_path']
        assert row['source'] == 'sources/' + module.replace('.', '/') + '.lean'
        assert row['object'] == 'lib/' + module.replace('.', '/') + '.olean'
        assert row['source_sha256'] == TARGET_SOURCE_PINS[module] == sha(source)
        assert source.stat().st_size == row['source_bytes']
        assert imports(source.read_bytes()) == row['imports']
        names = re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$', source.read_text(), re.M)
        # Qualify only simple local names; exact full endpoint equality remains required.
        assert row['audit_namespace'] == TARGET_AUDIT_NAMESPACES[module]
        full = [TARGET_AUDIT_NAMESPACES[module] + '.' + n if '.' not in n else n for n in names]
        assert all(n.startswith(TARGET_AUDIT_NAMESPACES[module] + '.') for n in full)
        assert full == row['endpoints'] == TARGET_ENDPOINTS[module]
        assert all(n in ready for n in row['imports'] if n.startswith('P196.'))
        assert module not in ready
        ready.add(module)
    for row in c['modules'].values():
        assert all(n in c['modules'] for n in row['imports'] if n.startswith('P196.'))
        for kind in ['source', 'object']:
            assert c['files'][row[kind]]['sha256'] == row[kind + '_sha256']
    reached = set()
    def visit(name):
        if name in c['targets']:
            for dep in c['targets'][name]['imports']:
                if dep.startswith('P196.'): visit(dep)
        else:
            assert name in c['modules']
            if name in reached: return
            reached.add(name)
            for dep in c['modules'][name]['imports']:
                if dep.startswith('P196.'): visit(dep)
    for module in c['target_order']: visit(module)
    assert sorted(reached) == c['target_reachable_project_dependencies']
    assert len(reached) == c['target_reachable_project_dependency_count']
    assert c['dependency_compilation_permitted'] is False and c['dependency_replay_repeated'] is False
    assert c['main_mutation_permitted'] is False
    assert sha(repo / c['restoration_helper']['path']) == c['restoration_helper']['sha256']
    assert sha(repo / c['publication_helper']['path']) == PUBLICATION_HELPER_SHA
    assert len(c['interrupted_native_attempts']) == 2
    for item in c['interrupted_native_attempts']:
        assert item['status'] == 'UNKNOWN_UNCOLLECTED'
        assert sha(repo / item['record_path']) == item['record_sha256']

def main():
    lane, out_arg, expected_manifest = sys.argv[1:4]
    assert lane in LANE_TARGETS
    out = Path(out_arg).resolve()
    assert out == (Path(os.environ['RUNNER_TEMP']) / ('d13-query13-seeds046-062-repair-' + lane)).resolve()
    out.mkdir(parents=True, exist_ok=True)
    manifest = DIR / ('source_pins_' + lane + '.json')
    receipt = out / 'strict-object-verification.json'
    assert not receipt.exists() and not (out / 'EXECUTION_GUARD.json').exists()
    assert os.environ['GITHUB_RUN_ATTEMPT'] == '1', 'A rerun requires a distinct reviewed source attempt'
    record = {'status': 'running', 'started_utc': utc(), 'actions': [], 'targets': {}, 'completed_targets': [],
              'source_commit': os.environ['GITHUB_SHA'], 'branch': os.environ['GITHUB_REF_NAME'],
              'lane': lane, 'dependency_compilation': False, 'dependency_replays_repeated': False,
              'old_receipts_rebound': False, 'graph_query_invocations': 0}
    atomic(receipt, record)
    try:
        assert sha(manifest) == expected_manifest
        c = json.loads(manifest.read_text())
        assert c['status'] == 'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT'
        assert c['lane'] == lane and c['branch'] == os.environ['GITHUB_REF_NAME']
        assert c['controller_sha256'] == sha(__file__)
        assert c['expected_compiler_sha256'] == COMPILER_SHA
        assert c['expected_checker_sha256'] == CHECKER_SHA and c['checker_source_commit'] == CHECKER_COMMIT
        assert query(['git', 'rev-parse', 'HEAD']) == os.environ['GITHUB_SHA']
        subprocess.run(['git', 'merge-base', '--is-ancestor', c['original_source_commit'], os.environ['GITHUB_SHA']], cwd=REPO, check=True)
        validate_plan(c, REPO)
        (out / 'source_pins.json').write_bytes(manifest.read_bytes())
        intent = {'status': 'RUNNING', 'invocations': 1, 'lane': lane, 'source_commit': os.environ['GITHUB_SHA'],
                  'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
                  'manifest_sha256': expected_manifest, 'controller_sha256': sha(__file__),
                  'started_utc': utc(), 'native_unknown_attempts_preserved': c['interrupted_native_attempts']}
        with (out / 'EXECUTION_GUARD.json').open('x') as f:
            f.write(json.dumps(intent, indent=2) + '\n'); f.flush(); os.fsync(f.fileno())
        atomic(out / 'RUNNING_INTENT.json', intent)
        helper = runpy.run_path(str(REPO / c['restoration_helper']['path']), run_name='copy_only_accepted569')
        payload, archive_path, recovery, original_unchanged = helper['restore'](
            c, REPO, out, download_pinned_artifact, sha)
        generated = {}
        def check_inputs():
            assert sha(manifest) == expected_manifest and sha(__file__) == c['controller_sha256']
            assert sha(REPO / c['restoration_helper']['path']) == c['restoration_helper']['sha256']
            for module, row in c['targets'].items():
                assert sha(REPO / row['public_source_path']) == TARGET_SOURCE_PINS[module]
            verify_input_files(c, payload, generated)
            original_unchanged()
        check_inputs()
        record.update(manifest_sha256=expected_manifest, modules=c['modules'], target_order=c['target_order'],
                      target_source_bindings=c['targets'], accepted569_recovery=recovery,
                      interrupted_native_attempts=c['interrupted_native_attempts'],
                      target_reachable_project_dependency_count=c['target_reachable_project_dependency_count'])
        atomic(out / 'preflight.json', {'status': 'passed', 'manifest_sha256': expected_manifest,
               'verified_dependency_count': 569, 'input_files': len(c['files']),
               'target_order': c['target_order'], 'initial_reachable': c['target_reachable_project_dependency_count'],
               'source_commit': os.environ['GITHUB_SHA'], 'lane': lane,
               'original_partial_master_preserved': True, 'future_imports_rejected': True})
        atomic(receipt, record)
        env = dict(os.environ, LEAN_NUM_THREADS='1')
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
        record.update(status='failed', completed_utc=utc(), error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt, record)
        guard = out / 'EXECUTION_GUARD.json'
        if guard.exists():
            state = json.loads(guard.read_text())
            state.update(status='RETURNED_PASS' if record['status'] == 'passed' else 'RETURNED_FAILURE',
                         receipt_sha256=sha(receipt), completed_utc=utc())
            atomic(guard, state)
    print(json.dumps({'status': record['status'], 'lane': lane,
                      'completed_targets': record['completed_targets'], 'receipt_sha256': sha(receipt)}), flush=True)

if __name__ == '__main__': main()
