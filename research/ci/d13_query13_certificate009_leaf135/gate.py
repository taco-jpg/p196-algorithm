#!/usr/bin/env python3
"""Only the sixteen original Leaf135 rows and their assembler; all279 accepted dependencies are copied only."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time, traceback, zipfile
import urllib.request, urllib.error, urllib.parse
import runpy
REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_query13_certificate009_leaf135'
CONTEXT_SHA = 'c39e36415f43ddde9aeaab1332cb06ccc2211eb946d9bd582b86b259d68e493a'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
PUBLICATION_HELPER_SHA = 'dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TARGET_SOURCE_PINS = {
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2160": "4b963912bd720049c53eb5825dfe4158589839c27c27e24afb0a1e17600a4883",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2161": "719736613d2ffb6775c3182753d6707cc6f55f13e8c44b82c14092e312c8dbf6",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2162": "b7bdf54243476e3f57236c90ba50265f35928153496f2f2adafcb06c17035029",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2163": "9cb435f92d0148a876cd5588e2ee5eacb09facb0409761b8559a8924dac382c1",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2164": "3adb43868845270b96116f2b5c916f16f071ba261178095f6e422b6d4b5402fb",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2165": "e01994f9454d319072d3549c5a08ca01f91fa5e35e0a48fbdbec28904a4ea1d7",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2166": "f7de0cf635c7a391d90a05e0202e76d2ec803a0b37942d982c57b0c19b66370c",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2167": "9e4fac95ce81055ba77fbaa9b72fbce979e61f0d920be86583b26eb89ccd403b",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2168": "9aee520891177dd4d9a5971d2163ab9e55ee6e79c63e47f1dad77aa6ac548349",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2169": "a71d26f00079445937288c7f478f0b5ae8f13240bc4e043d620a9192c26c5c7e",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2170": "f71fdeb64d863b4f48b9c4e2eefab1048483568ea89367a910d1e8ade4e1436c",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2171": "c49227fc6e8a4410a0a8b736bba5580c80ff7dd4c9ff21c62b36799c049afa7d",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2172": "9b899fcb6c83617065094c83594193f9fb9ee91ceb063ab5042bbe84d99f240b",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2173": "2bcdd18bd6bf4cb28fef3b7ba684966c3c8a4cef2b75e9025b29c6d45f204d68",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2174": "53a5c62a8237bb35db92fb5f26bc7305f0038230a91f5d3ce088c450667bd9de",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2175": "6b72b1843e42040d472e4e36c7a661bc835ddac7a45025b6216a80e7d97484e1",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf135": "8930bbcdd45b9c6fffa9d204fae13b039b16ee41f0e17c62ff5947e388b91f6c"
}
TARGET_ENDPOINTS = {
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2160": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2160.row_at_2160"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2161": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2161.row_at_2161"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2162": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2162.row_at_2162"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2163": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2163.row_at_2163"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2164": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2164.row_at_2164"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2165": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2165.row_at_2165"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2166": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2166.row_at_2166"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2167": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2167.row_at_2167"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2168": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2168.row_at_2168"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2169": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2169.row_at_2169"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2170": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2170.row_at_2170"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2171": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2171.row_at_2171"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2172": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2172.row_at_2172"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2173": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2173.row_at_2173"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2174": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2174.row_at_2174"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2175": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2175.row_at_2175"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf135": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf135.row_block_135"
  ]
}
LANE_TARGETS = {
  "coverage": [
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2160",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2161",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2162",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2163",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2164",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2165",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2166",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2167",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2168",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2169",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2170",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2171",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2172",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2173",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2174",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2175",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf135"
  ]
}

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
    assert c['modules'] == context['modules'] and len(c['modules']) == c['verified_dependency_count'] == 279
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
        # The common source prints four relative names within its pinned namespace.
        # All sixteen row sources and the compatibility leaf print full names.
        full = [('UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows.' + n)
                if module == 'P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows'
                else n for n in names]
        assert all(n.startswith('UniformSixRelaxationProbe.SavedQuery13ProductCoverage.') for n in full)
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
    assert out == (Path(os.environ['RUNNER_TEMP']) / ('d13-query13-certificate009-leaf135-' + lane)).resolve()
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
        helper = runpy.run_path(str(REPO / c['restoration_helper']['path']), run_name='copy_only_accepted279')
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
                      target_source_bindings=c['targets'], accepted279_recovery=recovery,
                      interrupted_native_attempts=c['interrupted_native_attempts'],
                      target_reachable_project_dependency_count=c['target_reachable_project_dependency_count'])
        atomic(out / 'preflight.json', {'status': 'passed', 'manifest_sha256': expected_manifest,
               'verified_dependency_count': 279, 'input_files': len(c['files']),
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
