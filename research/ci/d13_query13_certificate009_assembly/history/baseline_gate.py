#!/usr/bin/env python3
"""Only the sixteen original Leaf136 rows and their assembler; all296 accepted dependencies are copied only."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time, traceback, zipfile
import urllib.request, urllib.error, urllib.parse
import runpy
REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_query13_certificate009_leaf136'
CONTEXT_SHA = '14418efb69d99bc6106084e340b5197e731ec0c61f70b642f0ed1d817772704d'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
PUBLICATION_HELPER_SHA = 'dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TARGET_SOURCE_PINS = {
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2176": "6524fa4b62abfd0cc3e7e337aab87812fbf01f80c65e729a1d86d7d9c697dee9",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2177": "d3ad8f3d28944e7ffa96af24d06ab0df15c708c490a256bc8d3175d4c2495b57",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2178": "691737fc6bb9f59183249da84a4b9171baafabfa0ff9454fa08c2dd8f64a0b68",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2179": "4b932ed85589bc0bdf70e0019da8c30962898d175c721ef009516947666bfd9e",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2180": "b48520003a330c32e3e9e770b182335c313126bd1122c4bcbd542c71e71f2e77",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2181": "ceec1e92a72e6574f8839069d8bd3df4edbdf9a769da4cdc72f3d550ba0ce824",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2182": "22a598baf4f15ae9ae41135c26f445126135448eb50e04baaacd184cc8d1fd6a",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2183": "13096c384862ea5588c3d49f252e1b21ecd71bcfc6b4cea38b00670c12a04364",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2184": "e73c30ec353bff1b72bf08fe642b823844237d15db7018fcfed6bf31aa479995",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2185": "3c6d5b07519022153db4004320b55d0d20252dd725b96f0e1af5a829dd951545",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2186": "d03d571a1b35d37fca2240edefc16aef3773d10f4ae905c2dcf8551a23053399",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2187": "f622c91a98f7e6892df5e1c0f1b361fac973d21fd1498c81824cfa07b89c1237",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2188": "e4b8d9fcabc9e92a48fdbefb4149e35ed48165a0c4fe40ed38b7595e6164c7d6",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2189": "458b21fbb6d3e05b3797bca5cdd426dadd9fd72e6d45c654601869f72d58e235",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2190": "9a90538095031eb9a9a3d18e4c0e3657055b606ab3944e7b28b16e28d415981c",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2191": "39331bd8e8de1f227e3501f8f79b321cd3903d651c07beb79171cd9710ee53d8",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf136": "92b6c2419921002a01dbda5d69928b0e145bfa1af90925aaed81ef411379d94b"
}
TARGET_ENDPOINTS = {
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2176": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2176.row_at_2176"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2177": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2177.row_at_2177"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2178": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2178.row_at_2178"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2179": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2179.row_at_2179"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2180": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2180.row_at_2180"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2181": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2181.row_at_2181"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2182": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2182.row_at_2182"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2183": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2183.row_at_2183"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2184": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2184.row_at_2184"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2185": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2185.row_at_2185"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2186": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2186.row_at_2186"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2187": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2187.row_at_2187"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2188": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2188.row_at_2188"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2189": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2189.row_at_2189"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2190": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2190.row_at_2190"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2191": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2191.row_at_2191"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf136": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf136.row_block_136"
  ]
}
LANE_TARGETS = {
  "coverage": [
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2176",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2177",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2178",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2179",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2180",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2181",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2182",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2183",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2184",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2185",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2186",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2187",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2188",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2189",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2190",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2191",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf136"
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
    assert c['modules'] == context['modules'] and len(c['modules']) == c['verified_dependency_count'] == 296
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
    assert out == (Path(os.environ['RUNNER_TEMP']) / ('d13-query13-certificate009-leaf136-' + lane)).resolve()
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
        helper = runpy.run_path(str(REPO / c['restoration_helper']['path']), run_name='copy_only_accepted296')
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
                      target_source_bindings=c['targets'], accepted296_recovery=recovery,
                      interrupted_native_attempts=c['interrupted_native_attempts'],
                      target_reachable_project_dependency_count=c['target_reachable_project_dependency_count'])
        atomic(out / 'preflight.json', {'status': 'passed', 'manifest_sha256': expected_manifest,
               'verified_dependency_count': 296, 'input_files': len(c['files']),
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
