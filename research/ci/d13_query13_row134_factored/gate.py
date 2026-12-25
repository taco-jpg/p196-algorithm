#!/usr/bin/env python3
"""One original Certificate009 block134 pilot; all261 accepted dependencies are copied only."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time, traceback, zipfile
import urllib.request, urllib.error, urllib.parse
import runpy
REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_query13_row134_factored'
CONTEXT_SHA = '4d3c0df79db807d7cadc1378774e3369029c03b7bb7bf400fc12a29014bb9800'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
PUBLICATION_HELPER_SHA = 'dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TARGET_SOURCE_PINS = {
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows": "ce7f21de6d0c53e43d2b3ff631da25edb0a7b566d92d3f9dd2d48a76d265ca9c",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2144": "13b98e770294c4672ed6abe64a1d49be8d10fed19e4d02fc9fadf20ddfcbee6e",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2145": "1bca1bda520ee69aad4740c16b54bd232333df673856497720443c6226cd1673",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2146": "d07a6a7501b3f31b90a179acac163fa2e704ca82aa972df1d3c318aa40c98f8b",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2147": "8a490e855721a17e36375eb5cd696c535a3d92d57c6a2f3fb926b4ee29e5c866",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2148": "0196b0359f72feec20e60874d4b0e950f446ce03047f99384d3500d2c96cd415",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2149": "6c244aa7911acc8534150b1acd427af6157c7162766f8b0d4eb5180caf1c39f8",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2150": "a93d49ed2101eb495ce529de447c6b99c240e260cf1cc86a83547a2b2c810bd7",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2151": "115cce37aed173187b9c57690c32c93dece37974ba7c968c7ed688d87ceceef7",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2152": "75bb9bbe4a30efe1fcaaa4a7d3fb7cdc2ec75dd60f797d4bf495dc9fb2699166",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2153": "2e859efa4ddcdd041f718c6b6a549499750e56bbf2d7c76706fc0235833d8234",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2154": "e152c18cb62e9c4b35481305c8ce9ff60165f7c23d8eca020c83abb042c40cac",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2155": "4c60f1736b5a365807724d34b9cf58266ec026e1f3fa1148335a1c14f76deaee",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2156": "9c8cb91b8974e4d3b0b375042d986abe0106dedd6894b1f3a0112056b7ee5edb",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2157": "6522e74a97160bfc4853c1684df1fa7612f18736256811cfb33f1390c24d3462",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2158": "fbfdb60b15ca5e5fc8ecf8eb50a1d074b47735d542f59c83ec89fce6e473786b",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2159": "3dbb3d4d5fad86213c059559fae5ba1d64f6328be20c5cd58ebbecae5df7ce69",
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf134": "e463df105ec1d717ce3a5e4a9725551561323f1c28c500c73aa8f5299c93e473"
}
TARGET_ENDPOINTS = {
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows.final_observation_of_lookups",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows.pair_of_lookups",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows.all_allowed_map",
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows.raw_row_of_lists"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2144": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2144.row_at_2144"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2145": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2145.row_at_2145"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2146": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2146.row_at_2146"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2147": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2147.row_at_2147"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2148": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2148.row_at_2148"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2149": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2149.row_at_2149"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2150": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2150.row_at_2150"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2151": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2151.row_at_2151"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2152": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2152.row_at_2152"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2153": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2153.row_at_2153"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2154": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2154.row_at_2154"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2155": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2155.row_at_2155"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2156": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2156.row_at_2156"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2157": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2157.row_at_2157"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2158": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2158.row_at_2158"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2159": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2159.row_at_2159"
  ],
  "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf134": [
    "UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf134.row_block_134"
  ]
}
LANE_TARGETS = {
  "coverage": [
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2144",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2145",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2146",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2147",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2148",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2149",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2150",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2151",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2152",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2153",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2154",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2155",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2156",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2157",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2158",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2159",
    "P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Leaf134"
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
    assert c['modules'] == context['modules'] and len(c['modules']) == c['verified_dependency_count'] == 261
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
    assert out == (Path(os.environ['RUNNER_TEMP']) / ('d13-query13-row134-factored-' + lane)).resolve()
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
        helper = runpy.run_path(str(REPO / c['restoration_helper']['path']), run_name='copy_only_accepted261')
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
                      target_source_bindings=c['targets'], accepted261_recovery=recovery,
                      interrupted_native_attempts=c['interrupted_native_attempts'],
                      target_reachable_project_dependency_count=c['target_reachable_project_dependency_count'])
        atomic(out / 'preflight.json', {'status': 'passed', 'manifest_sha256': expected_manifest,
               'verified_dependency_count': 261, 'input_files': len(c['files']),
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
