"""Stage exact accepted components and run two unchanged metadata producers once.

No Lean, artifact validator, discovery, original query, commit, ref, issue or
Git-object mutation is performed. Output blobs remain inert review material.
"""
from pathlib import Path, PurePosixPath
import argparse, fnmatch, hashlib, json, os, re, resource, shutil
import subprocess, sys, time, traceback, urllib.request

REPOSITORY = 'taco-jpg/p196-algorithm'
CONTROL = 'research/checkpoints/d64b-whole174-preparation'
EXPECTED_BRANCH = 'research/d64b-whole174-preparation'
BASE = 'b9a560145058e4fd6d4e424655a6f41c11ea195c'
BASE_TREE = '8910304aa744b84305795029bfb810b07082c125'
D = Path('/workspace/library-files/.scratch-d64b-whole174-exclusion')
P15 = Path('/workspace/library-files/.scratch-d64b-whole17415-exclusion/ci/final/payload')
P16 = Path('/workspace/library-files/.scratch-d64b-three174169-fifths-opening-once/ci/final/payload')
ROOT_MODULE = 'P196.N228RootPrefix174.WholeExclusion'
GIT_WORK = Path(os.environ['GITHUB_WORKSPACE']).resolve()
OUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-whole174-preparation'
HEX = re.compile(r'[0-9a-f]{40}\Z')
STATIC_MAP = {
    'git_blob': '9d0e89176874750dfb7a5fe50b75d55566aba3d9',
    'sha256': 'e455aa5dbdc47a6d9507bf987932011c74c1beddf4c27bfb0271f1c051df1636',
    'bytes': 208405}
UNION_PRODUCER = {
    'git_blob': 'd0d8692371aca0dae23964da3f537e156fee3fdc',
    'sha256': '16d40367d1aab8f25eb33f8dbcd828693ef62b674c099d7bff731a4b3135f3c9',
    'bytes': 9010}
CANONICAL_PRODUCER = {
    'git_blob': 'a82015718dad5d9265af723c82df420bc65b17d1',
    'sha256': 'b5def1caebd9a0b3e6e8c609b5df18f2be0b78d92513bcfeb36ea3ae22029baf',
    'bytes': 15685}
REVIEW_PINS = {
    'producer_source_review.json': {
        'git_blob': '013a0f89cbdf1739a2ea70c310833a639b3ed028',
        'sha256': 'c4dd4f4ea103e7217c6ef01f2d8d1834bffb62f15785018d10a913d1710faa02',
        'bytes': 8959},
    'producer_guard_addendum.json': {
        'git_blob': '5ef9f2057e31a93d13a4d70de59b4aed4dfea027',
        'sha256': '8df0474bc1b9af91e0c60c2c4a1fb02eff16c0db24e8d9c0283b4c1515d70f76',
        'bytes': 2437}}
WHOLE15_MANIFEST = P15 / 'research/checkpoints/d64b-whole17415-forced16-gates/manifest.json'
WHOLE16_MANIFEST = P16 / 'research/checkpoints/d64b-whole17416-opening-gates/manifest.json'
RAW_NAMES = ['gate', 'execution', 'peer', 'frozen', 'publication']

def encode(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode()

def identity(body):
    return {'bytes': len(body), 'sha256': hashlib.sha256(body).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(body)).encode() + b'\0' + body).hexdigest()}

def check(body, expected):
    actual = identity(body)
    for key in actual:
        assert actual[key] == expected[key], (key, actual[key], expected[key])
    return actual

def read_json(path):
    return json.loads(Path(path).read_bytes())

def write_new(path, body):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        assert stream.write(body) == len(body)
        stream.flush()
        os.fsync(stream.fileno())

def pin(path):
    return {'path': str(path), **identity(path.read_bytes())}

def git(*args):
    done = subprocess.run(['git', *args], cwd=GIT_WORK, check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return done.stdout.decode().strip()

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3, 2 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))

def checked(path, expected):
    body = Path(path).read_bytes()
    check(body, expected)
    return body

def safe_relative(name):
    parsed = PurePosixPath(name)
    assert not parsed.is_absolute() and parsed.parts
    assert parsed.as_posix() == name and '\\' not in name
    assert all(part not in ('.', '..') for part in parsed.parts)
    return Path(*parsed.parts)

def safe_staging_path(name):
    parsed = PurePosixPath(name)
    assert parsed.is_absolute() and parsed.as_posix() == name
    assert '\\' not in name and '..' not in parsed.parts
    path = Path(name)
    assert any(root in path.parents for root in [D, P15, P16])
    return path

def emit(name, body):
    assert len(body) <= 8 * 1024**2
    text = body.decode('utf-8')
    parts = [text[i:i + 4096] for i in range(0, len(text), 4096)]
    header = {'name': name, **identity(body),
              'encoding': 'utf-8-json-chunks', 'chunk_count': len(parts)}
    print('D64B_METADATA_FILE_BEGIN ' + json.dumps(header, ensure_ascii=True), flush=True)
    for index, part in enumerate(parts):
        print('D64B_METADATA_FILE_CHUNK ' + json.dumps(
            {'name': name, 'index': index, 'content': part}, ensure_ascii=True), flush=True)
    print('D64B_METADATA_FILE_END ' + json.dumps(header, ensure_ascii=True), flush=True)

def accepted_parent_records(expected_base, expected_tree):
    parent = read_json(D / 'accepted_parent.json')
    assert parent['status'] == 'PASS_EXACT_ACCEPTED_WHOLE15_PARENT'
    BASE, TREE = parent['source_commit'], parent['source_tree']
    assert re.fullmatch('[0-9a-f]{40}', BASE) and re.fullmatch('[0-9a-f]{40}', TREE)
    fifteen_path = P15 / 'research/checkpoints/d64b-whole17415-forced16-gates/manifest.json'
    fifteen = json.loads(checked(fifteen_path, parent['manifest']))
    gate = json.loads(checked(parent['gate']['path'], parent['gate']))
    execution = json.loads(checked(parent['execution']['path'], parent['execution']))
    peer = json.loads(checked(parent['peer']['path'], parent['peer']))
    frozen = json.loads(checked(parent['frozen']['path'], parent['frozen']))
    publication = json.loads(checked(parent['publication']['path'], parent['publication']))
    assert gate['source_commit'] == execution['source_commit'] == peer['source_commit'] == BASE
    assert gate['status'].startswith('PASS') and peer['status'].startswith('PASS')
    assert execution['status'] == 'PASS' and execution['validator_runs'] == 1
    assert execution['validator_returncode'] == 0 and execution['failure'] is None
    assert execution['gate']['sha256'] == parent['gate']['sha256']
    peer_gate_sha = peer.get('validated_gate_sha256', peer.get('gate', {}).get('sha256'))
    assert peer_gate_sha == parent['gate']['sha256']
    peer_execution_sha = peer.get('validation_execution_sha256', peer.get('execution', {}).get('sha256'))
    assert peer_execution_sha == parent['execution']['sha256']
    for execution_key, gate_key in [('canonical_run_id', 'run_id'),
                                    ('canonical_job_id', 'job_id'),
                                    ('canonical_artifact_id', 'artifact_id')]:
        assert execution[execution_key] == gate[gate_key], execution_key
    for key in ['run_id', 'job_id', 'artifact_id']:
        assert peer[key] == gate[key], ('peer canonical identity', key)
    assert publication['canonical_commit'] == BASE
    assert publication['status'] == 'PUBLISHED_EXACT_READBACK'
    assert publication['all_comment_readbacks_exact'] is True
    assert publication['full_source_reconstruction_exact'] is True
    assert publication['gate']['sha256'] == parent['gate']['sha256']
    assert publication['canonical_run_id'] == gate['run_id']
    assert publication['canonical_job_id'] == gate['job_id']
    assert publication['independent_actual_artifact_review']['sha256'] == parent['peer']['sha256']
    assert publication['frozen_manifest']['sha256'] == parent['frozen']['sha256']
    assert frozen['status'].startswith('PASS')
    assert frozen['canonical']['commit'] == BASE and frozen['canonical']['tree'] == TREE
    for key in ['run_id', 'job_id', 'artifact_id']:
        assert frozen['canonical'][key] == gate[key], ('frozen canonical identity', key)
    assert frozen['canonical_gate']['sha256'] == parent['gate']['sha256']
    assert frozen['validator_execution']['sha256'] == parent['execution']['sha256']
    assert frozen['independent_actual_artifact_review']['sha256'] == parent['peer']['sha256']
    assert gate['source_closure_manifest']['sha256'] == parent['manifest']['sha256']
    assert len(fifteen['modules']) == 312
    assert fifteen['requested_lane_roots'] == ['P196.N228RootPrefix17415.FifteenExclusion', 'P196.N228RootPrefix174.SixteenForced']
    assert BASE == expected_base and TREE == expected_tree
    records = {'gate': gate, 'execution': execution, 'peer': peer,
               'frozen': frozen, 'publication': publication}
    for name in RAW_NAMES:
        assert parent[name]['path'] == str(D / 'accepted/whole15' / (name + '.json'))
    return parent, records, fifteen

parser = argparse.ArgumentParser()
parser.add_argument('--context-sha256', required=True)
args = parser.parse_args()
assert re.fullmatch('[0-9a-f]{64}', args.context_sha256)
context_path = GIT_WORK / CONTROL / 'execution_context.json'
context_raw = context_path.read_bytes()
assert hashlib.sha256(context_raw).hexdigest() == args.context_sha256
context = json.loads(context_raw)
assert context['schema'] == 'p196-whole174-github-runner-preparation-context-v1'
assert context['status'] == 'READY_EXACT_ACCEPTED_WHOLE15_PARENT_AND_REVIEWED_METADATA_ONLY'
assert context['repository'] == REPOSITORY and context['branch'] == EXPECTED_BRANCH
assert context['canonical_parent'] == BASE and context['canonical_parent_tree'] == BASE_TREE
assert context['whole15_acceptance_complete'] is True
assert context['local_preparation_disabled_after_remote_activation'] is True
assert context['source_union_preparer'] == UNION_PRODUCER
assert context['canonical_preparer'] == CANONICAL_PRODUCER
assert context['static_mapping'] == STATIC_MAP
assert context['automatic_retry_forbidden'] is True
check(Path(__file__).read_bytes(), context['wrapper'])
assert os.environ['GITHUB_REPOSITORY'] == REPOSITORY
assert os.environ['GITHUB_EVENT_NAME'] == 'push'
assert os.environ['GITHUB_REF'] == 'refs/heads/' + EXPECTED_BRANCH
assert os.environ['GITHUB_RUN_ATTEMPT'] == '1'
source_commit = os.environ['GITHUB_SHA']
assert HEX.fullmatch(source_commit)
assert git('rev-parse', 'HEAD') == source_commit
assert git('show', '-s', '--format=%P', 'HEAD').split() == [BASE]
assert git('rev-parse', BASE + '^{tree}') == BASE_TREE
assert not git('status', '--porcelain')
assert not OUT.exists()
assert Path('/workspace').is_dir() and not list(Path('/workspace').iterdir())
OUT.mkdir(parents=True)
write_new(OUT / 'execution_context.json', context_raw)
write_new(OUT / 'wrapper.py.txt', Path(__file__).read_bytes())
run_id = int(os.environ['GITHUB_RUN_ID'])
token = os.environ['GH_TOKEN']
api_root = 'https://api.github.com/repos/' + REPOSITORY + '/'

def api_get(relative):
    allowed = (
        re.fullmatch(r'actions/runs/[0-9]+', relative)
        or relative == 'actions/runs?head_sha=' + source_commit + '&event=push&per_page=100')
    assert allowed, relative
    request = urllib.request.Request(api_root + relative, method='GET',
        headers={'Authorization': 'Bearer ' + token,
                 'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28'})
    with urllib.request.urlopen(request, timeout=60) as response:
        body = response.read(32 * 1024**2 + 1)
        assert len(body) <= 32 * 1024**2
    return json.loads(body)

output_blobs = {}
emitted_blobs = set()
output_blob_bytes = 0

def preserve_output(label, body):
    global output_blob_bytes
    safe_relative(label)
    expected = identity(body)
    target = OUT / 'output_blobs' / (expected['git_blob'] + '.txt')
    if target.exists():
        check(target.read_bytes(), expected)
    else:
        output_blob_bytes += len(body)
        assert output_blob_bytes <= 32 * 1024**2
        write_new(target, body)
    if label in output_blobs:
        assert output_blobs[label] == expected
    output_blobs[label] = expected
    if expected['git_blob'] not in emitted_blobs:
        emit('output_blobs/' + expected['git_blob'] + '.txt', body)
        emitted_blobs.add(expected['git_blob'])
    return expected

stage = 'checked-context-before-inputs'
steps = []
dispatches = []
started = time.monotonic()
authority_pin = None
receipt = None
snapshot_pin = None
try:
    actual_run = api_get('actions/runs/' + str(run_id))
    assert actual_run['head_sha'] == source_commit
    assert actual_run['event'] == 'push' and actual_run['run_attempt'] == 1
    assert actual_run['head_branch'] == EXPECTED_BRANCH
    all_runs = api_get('actions/runs?head_sha=' + source_commit + '&event=push&per_page=100')
    assert all_runs['total_count'] == 1
    assert [row['id'] for row in all_runs['workflow_runs']] == [run_id]
    write_new(OUT / 'actual_workflow_run.json', encode(actual_run))

    static_raw = (GIT_WORK / CONTROL / 'static_input_mapping.json').read_bytes()
    check(static_raw, STATIC_MAP)
    static = json.loads(static_raw)
    assert static['candidate_parent'] == BASE and static['candidate_tree'] == BASE_TREE
    assert static['roots'] == {'D': str(D), 'P15': str(P15), 'P16': str(P16)}
    assert static['counts'] == {'physical_paths': 520, 'unique_blobs': 353,
                               'physical_bytes': 6229541, 'unique_bytes': 5620173}
    static_entries = {row['path']: row['pin'] for row in static['files']}
    assert len(static_entries) == len(static['files']) == 520
    input_raw = (GIT_WORK / CONTROL / 'input_manifest.json').read_bytes()
    check(input_raw, context['input_manifest'])
    manifest = json.loads(input_raw)
    assert manifest['schema'] == 'p196-whole174-remote-preparation-inputs-v1'
    assert manifest['repository'] == REPOSITORY
    assert manifest['static_mapping'] == STATIC_MAP
    entries, unique = manifest['physical_files'], manifest['unique_blobs']
    dynamic_paths = {str(D / 'accepted_parent.json')}
    dynamic_paths.update(str(D / 'accepted/whole15' / (name + '.json')) for name in RAW_NAMES)
    assert set(entries) == set(static_entries) | dynamic_paths
    assert not set(static_entries) & dynamic_paths
    assert len(entries) == context['input_physical_file_count'] == 526
    assert len(unique) == context['unique_input_blob_count']
    assert set(unique) == {row['git_blob'] for row in entries.values()}
    assert sum(row['bytes'] for row in entries.values()) == context['input_physical_bytes']
    assert sum(row['bytes'] for row in entries.values()) < 16 * 1024**2
    assert sum(row['bytes'] for row in unique.values()) == context['unique_input_bytes']
    for path, expected in static_entries.items():
        assert all(entries[path][key] == value for key, value in expected.items()), path
    for name in RAW_NAMES:
        expected = context['whole15_records'][name]
        path = str(D / 'accepted/whole15' / (name + '.json'))
        assert expected['path'] == path
        assert all(entries[path][key] == expected[key] for key in ['bytes', 'sha256', 'git_blob'])
    parent_index = context['accepted_parent']
    assert parent_index['path'] == str(D / 'accepted_parent.json')
    assert all(entries[parent_index['path']][key] == parent_index[key]
               for key in ['bytes', 'sha256', 'git_blob'])
    forbidden = [D / 'accepted_source_union.json', D / 'component_acceptance_binding.json',
                 D / 'ci/final', D / 'remote_preparation_authority.json']
    assert all(not path.exists() for path in forbidden)
    raw_inputs = {}
    for blob, row in unique.items():
        assert HEX.fullmatch(blob) and row['git_blob'] == blob
        relative = CONTROL + '/inputs/' + blob + '.txt'
        assert row['repository_path'] == relative
        source = GIT_WORK / relative
        assert source.is_file() and not source.is_symlink()
        body = source.read_bytes()
        check(body, row)
        assert git('rev-parse', 'HEAD:' + relative) == blob
        raw_inputs[blob] = body
    write_new(OUT / 'input_manifest.json', input_raw)
    write_new(OUT / 'static_input_mapping.json', static_raw)
    for blob, body in raw_inputs.items():
        write_new(OUT / 'input_blobs' / (blob + '.txt'), body)
    for absolute, row in entries.items():
        path = safe_staging_path(absolute)
        assert row['path'] == absolute
        assert not any(path == p or p in path.parents for p in forbidden)
        assert not path.exists()
        write_new(path, raw_inputs[row['git_blob']])
        check(path.read_bytes(), row)
    assert all(not path.exists() for path in forbidden)
    check((D / 'prepare_accepted_source_union.py').read_bytes(), UNION_PRODUCER)
    check((D / 'prepare_canonical.py').read_bytes(), CANONICAL_PRODUCER)
    for name, expected in REVIEW_PINS.items():
        body = (GIT_WORK / CONTROL / 'reviews' / name).read_bytes()
        check(body, expected)
        assert json.loads(body)['status'].startswith('PASS')
        write_new(OUT / 'reviews' / name, body)
    adapter_review_raw = (GIT_WORK / CONTROL / 'reviews/adapter_source_review.json').read_bytes()
    check(adapter_review_raw, context['adapter_source_review'])
    adapter_review = json.loads(adapter_review_raw)
    assert adapter_review['status'] == 'PASS'
    assert adapter_review['wrapper_sha256'] == context['wrapper']['sha256']
    write_new(OUT / 'reviews/adapter_source_review.json', adapter_review_raw)

    parent, parent_records, fifteen = accepted_parent_records(BASE, BASE_TREE)
    check((D / 'accepted_parent.json').read_bytes(), parent_index)
    for name in RAW_NAMES:
        assert parent[name]['path'] == context['whole15_records'][name]['path']
        assert all(parent[name][key] == context['whole15_records'][name][key]
                   for key in ['bytes', 'sha256', 'git_blob'])
    assert all(parent['manifest'][key] == static_entries[str(WHOLE15_MANIFEST)][key]
               for key in ['bytes', 'sha256', 'git_blob'])
    assert fifteen['selected_modules'] == 118 and fifteen['endpoint_audits'] == 4
    assert fifteen['minimum_fresh_replays'] == 3
    accepted16 = read_json(D / 'accepted_whole17416_binding.json')
    assert accepted16['status'].startswith('PASS')
    component16 = accepted16['accepted_component']
    assert component16['source_commit'] == 'f44d7fe90b4d4bbad8d75c9c75e1eca1b4993b33'
    assert component16['manifest']['git_blob'] == '60f9ab6915973bed575edaff8a755857ac573bde'
    check(WHOLE16_MANIFEST.read_bytes(), component16['manifest'])
    for name in RAW_NAMES:
        path = D / 'accepted/whole17416' / (name + '.json')
        check(path.read_bytes(), component16[name])
    source_review = read_json(D / 'independent_source_review.json')
    assert source_review['status'].startswith('PASS')

    base_entries = {}
    for line in git('ls-tree', '-r', '--full-tree', BASE).splitlines():
        meta, path = line.split('\t', 1)
        mode, kind, sha = meta.split()
        base_entries[path] = {'mode': mode, 'type': kind, 'sha': sha}
    source_parent = read_json(D / 'parent_source_readback.json')
    controls_parent = read_json(D / 'parent_control_readback.json')
    assert source_parent['base_commit'] == controls_parent['base_commit'] == BASE
    assert source_parent['base_tree'] == controls_parent['base_tree'] == BASE_TREE
    actual_rows = []
    for row in source_parent['rows']:
        path = row['path']
        assert path == 'lean/' + row['module'].replace('.', '/') + '.lean'
        actual = base_entries.get(path)
        physical = (P15 / path if row['present_exactly'] else
                    D / 'source' / path if row['module'] == ROOT_MODULE else P16 / path)
        check(physical.read_bytes(), row)
        if row['present_exactly']:
            assert actual and actual['type'] == 'blob' and actual['mode'] == '100644'
            assert actual['sha'] == row['actual_parent_entry']['sha'] == row['git_blob']
        else:
            assert actual is None and row['actual_parent_entry'] is None
        actual_rows.append({'module': row['module'], 'path': path, 'actual': actual})
    assert len(actual_rows) == 326 and len({row['module'] for row in actual_rows}) == 326
    assert sum(row['actual'] is not None for row in actual_rows) == 312
    for path, row in controls_parent['actual_path_identities'].items():
        actual = base_entries[path]
        assert actual['mode'] == '100644' and actual['type'] == 'blob'
        assert actual['sha'] == row['sha'], path
    actual_workflows = {path for path in base_entries
                        if re.fullmatch(r'\.github/workflows/[^/]+\.ya?ml', path)}
    assert actual_workflows == set(controls_parent['workflows'])
    assert len(actual_workflows) == 30
    for path, row in controls_parent['workflows'].items():
        assert identity(row['body'].encode())['git_blob'] == base_entries[path]['sha'] == row['sha']
        match = re.search(r'(?m)^  push:\s*\n    branches: \[([^\]]+)\]', row['body'])
        assert match, path
        patterns = [item.strip().strip('"\'') for item in match.group(1).split(',')]
        assert not any(fnmatch.fnmatchcase(EXPECTED_BRANCH, item) for item in patterns), path
    parent_audit = {'status': 'PASS_FRESH_ACTUAL_PINNED_BASE_IDENTITIES',
        'base_commit': BASE, 'base_tree': BASE_TREE, 'sources': actual_rows,
        'actual_control_paths': controls_parent['actual_path_identities'],
        'metadata_workflow_isolation_count': 30,
        'identity_readback_is_not_parent_acceptance': True}
    write_new(OUT / 'actual_base_identity_audit.json', encode(parent_audit))
    stage = 'all-exact-inputs-and-actual-acceptance-bound'

    authority = {
        'schema': 'p196-whole174-remote-preparation-authority-v1',
        'status': 'REMOTE_METADATA_PREPARATION_STARTED_ONCE_LOCAL_PREPARATION_DISABLED',
        'repository': REPOSITORY, 'preparation_commit': source_commit,
        'preparation_tree': git('rev-parse', 'HEAD^{tree}'), 'immediate_parent': BASE,
        'canonical_parent': BASE, 'canonical_parent_tree': BASE_TREE,
        'run_id': run_id, 'run_attempt': 1, 'job_label': os.environ['GITHUB_JOB'],
        'context': identity(context_raw), 'inputs': identity(input_raw),
        'static_mapping': STATIC_MAP, 'accepted_parent': pin(D / 'accepted_parent.json'),
        'source_union_preparer': UNION_PRODUCER, 'canonical_preparer': CANONICAL_PRODUCER,
        'adapter_source_review': context['adapter_source_review'],
        'local_preparation_disabled': True, 'automatic_retry_forbidden': True,
        'source_union_dispatches_before_authority': 0,
        'canonical_preparer_dispatches_before_authority': 0,
        'child_address_space_bytes': 2 * 1024**3, 'child_cpu_seconds': 120,
        'child_wall_seconds': 180, 'compiler_invocations': 0,
        'validator_invocations': 0, 'original_queries': 0,
        'Git_object_mutations': 0, 'canonical_ref_mutations': 0}
    authority_raw = encode(authority)
    write_new(OUT / 'remote_preparation_authority.json', authority_raw)
    write_new(D / 'remote_preparation_authority.json', authority_raw)
    authority_pin = identity(authority_raw)
    emit('remote_preparation_authority.json', authority_raw)
    stage = 'exclusive-authority-persisted-before-first-child'
    child_env = {key: value for key, value in os.environ.items()
                 if key not in ['GH_TOKEN', 'GITHUB_TOKEN', 'INPUT_GITHUB_TOKEN']}

    def run_child(label, filename):
        assert label not in [row['label'] for row in dispatches]
        assert (label, filename) in [
            ('source_union', 'prepare_accepted_source_union.py'),
            ('canonical_preparation', 'prepare_canonical.py')]
        command = [sys.executable, str(D / filename)]
        dispatch = {'schema': 'p196-once-metadata-child-dispatch-v1',
            'status': 'DISPATCH_RESERVED_ONCE_NO_AUTOMATIC_RETRY',
            'label': label, 'command': command, 'source': pin(D / filename),
            'preparation_commit': source_commit, 'run_id': run_id,
            'authority': authority_pin,
            'missing_execution_receipt_means_unknown_no_retry': True}
        write_new(OUT / (label + '_dispatch.json'), encode(dispatch))
        emit(label + '_dispatch.json', encode(dispatch))
        dispatches.append(dispatch)
        before = time.monotonic()
        try:
            done = subprocess.run(command, cwd=D, env=child_env,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                timeout=180, preexec_fn=limits)
            log = done.stdout
            step = {'label': label, 'command': command,
                    'status': 'PASS' if done.returncode == 0 else 'FAILED_NO_RETRY',
                    'returncode': done.returncode,
                    'elapsed_seconds': time.monotonic() - before, 'failure': None}
        except BaseException as error:
            log = getattr(error, 'stdout', None) or b''
            step = {'label': label, 'command': command,
                    'status': 'UNKNOWN_INTERRUPTED_NO_RETRY', 'returncode': None,
                    'elapsed_seconds': time.monotonic() - before,
                    'timeout_seconds': 180 if isinstance(error, subprocess.TimeoutExpired) else None,
                    'failure': {'type': type(error).__name__, 'message': str(error)}}
            write_new(OUT / (label + '.log'), log)
            step['log'] = pin(OUT / (label + '.log'))
            write_new(OUT / (label + '_execution.json'), encode(step))
            steps.append(step)
            emit(label + '_execution.json', encode(step))
            if log:
                emit(label + '.log', log)
            raise
        write_new(OUT / (label + '.log'), log)
        step['log'] = pin(OUT / (label + '.log'))
        write_new(OUT / (label + '_execution.json'), encode(step))
        steps.append(step)
        emit(label + '_execution.json', encode(step))
        emit(label + '.log', log)
        assert done.returncode == 0, (label, done.returncode)
        return step

    stage = 'source-union-child-reserved'
    run_child('source_union', 'prepare_accepted_source_union.py')
    union_path = D / 'accepted_source_union.json'
    union = read_json(union_path)
    assert union['status'] == 'PASS_EXACT_ACCEPTED_COMPONENT_SOURCE_UNION'
    assert union['base_commit'] == BASE and union['base_tree'] == BASE_TREE
    assert union['root'] == ROOT_MODULE
    assert union['counts'] == {'closure': 326, 'accepted_parent_sources': 312,
        'additional_sources': 14, 'new_math': 1, 'new_endpoints': 1, 'shared_source_conflicts': 0}
    assert union['producer'] == UNION_PRODUCER
    assert union['parent_acceptance'] == identity((D / 'accepted_parent.json').read_bytes())
    assert len(union['modules']) == 326 and len(union['prospective_baseline']) == 312
    assert len(union['prospective_selected']) == 14 and ROOT_MODULE in union['prospective_selected']
    assert set(union['modules']) == {row['module'] for row in source_parent['rows']}
    for row in source_parent['rows']:
        actual = union['modules'][row['module']]
        assert all(actual[key] == row[key] for key in ['path', 'git_blob', 'sha256', 'bytes'])
        check(Path(actual['physical_source']).read_bytes(), actual)
    assert not (D / 'ci/final').exists()
    stage = 'actual-source-union-created-once'

    component15 = {'status': 'PASS', 'source_commit': BASE, 'source_tree': BASE_TREE,
                   'manifest': pin(WHOLE15_MANIFEST), 'acceptance_index': pin(D / 'accepted_parent.json')}
    component16_current = {'status': 'PASS', 'source_commit': component16['source_commit'],
        'source_tree': component16['source_tree'], 'manifest': pin(WHOLE16_MANIFEST),
        'accepted_binding': pin(D / 'accepted_whole17416_binding.json')}
    retained = {'whole15/accepted_parent.json': pin(D / 'accepted_parent.json'),
                'whole15/manifest.json': pin(WHOLE15_MANIFEST),
                'whole17416/manifest.json': pin(WHOLE16_MANIFEST),
                'whole17416/accepted_binding.json': pin(D / 'accepted_whole17416_binding.json')}
    for name in RAW_NAMES:
        first = D / 'accepted/whole15' / (name + '.json')
        second = D / 'accepted/whole17416' / (name + '.json')
        component15[name] = pin(first)
        component16_current[name] = pin(second)
        retained['whole15/' + name + '.json'] = pin(first)
        retained['whole17416/' + name + '.json'] = pin(second)
    retained['minimal_composition_source_review.json'] = pin(D / 'independent_source_review.json')
    for name in [*REVIEW_PINS, 'adapter_source_review.json']:
        retained['metadata_reviews/' + name] = pin(OUT / 'reviews' / name)
    for name in ['execution_context.json', 'wrapper.py.txt', 'input_manifest.json',
                 'static_input_mapping.json', 'actual_base_identity_audit.json',
                 'remote_preparation_authority.json', 'source_union_dispatch.json',
                 'source_union_execution.json', 'source_union.log']:
        retained['metadata_runtime/' + name] = pin(OUT / name)
    binding = {
        'schema': 'p196-whole174-actual-component-acceptance-binding-v1',
        'status': 'PASS_EXACT_COMPONENT_ACCEPTANCE_BINDING',
        'base_commit': BASE, 'base_tree': BASE_TREE,
        'source_union_sha256': identity(union_path.read_bytes())['sha256'],
        'source_union': pin(union_path),
        'components': {
            'whole15': component15,
            'whole17416': component16_current,
            'minimal_composition_source_review': {
                'status': 'PASS', 'kind': 'SOURCE_ONLY_REVIEW_NOT_CANONICAL_ACCEPTANCE',
                'review': pin(D / 'independent_source_review.json'),
                'source': pin(D / 'source/lean/P196/N228RootPrefix174/WholeExclusion.lean')}},
        'retained_files': retained,
        'binding_created_after_actual_source_union': True,
        'raw_acceptance_records_preserved_unchanged': True,
        'source_union_execution': pin(OUT / 'source_union_execution.json'),
        'preparation_authority': authority_pin,
        'compiler_invocations': 0, 'validator_invocations': 0, 'original_queries': 0,
        'canonical_activation_authorized': False, 'P196_status': 'UNRESOLVED'}
    write_new(D / 'component_acceptance_binding.json', encode(binding))
    emit('component_acceptance_binding.json', encode(binding))
    stage = 'actual-union-and-raw-acceptance-binding-written'

    stage = 'canonical-preparation-child-reserved'
    run_child('canonical_preparation', 'prepare_canonical.py')
    stage = 'both-exact-metadata-producers-completed'
    final = D / 'ci/final'
    prepared = read_json(final / 'prepared_payload.json')
    assert prepared['status'] == 'INERT_INDEPENDENT_CONTROLS_REVIEW_REQUIRED'
    assert prepared['base_commit'] == prepared['expected_parent'] == BASE
    assert prepared['base_tree'] == BASE_TREE
    assert prepared['expected_counts'] == {
        'closure': 326, 'baseline': 312, 'selected': 14, 'minimum_fresh': 1, 'audits': 1}
    assert prepared['proof_source_bytes_unchanged_from_union'] is True
    assert prepared['no_existing_base_file_modifications'] is True
    assert prepared['new_math_modules'] == 1 and prepared['ported_component_modules'] == 13
    assert len([path for path in prepared['added_paths'] if path.endswith('.lean')]) == 14
    assert all(path not in base_entries for path in prepared['added_paths'])
    assert set(prepared['added_paths']) <= set(prepared['physical_payload_paths'])
    assert not any(path.is_symlink() for path in (final / 'payload').rglob('*'))
    actual_payload_paths = {path.relative_to(final / 'payload').as_posix()
                            for path in (final / 'payload').rglob('*') if path.is_file()}
    assert actual_payload_paths == set(prepared['physical_payload_paths'])
    for path, expected in prepared['physical_payload_paths'].items():
        relative = safe_relative(path)
        body = (final / 'payload' / relative).read_bytes()
        check(body, expected)
        if path in base_entries:
            assert expected['git_blob'] == base_entries[path]['sha'], path
    manifest_body = (final / 'payload' / prepared['manifest_path']).read_bytes()
    check(manifest_body, prepared['manifest'])
    canonical_manifest = json.loads(manifest_body)
    assert canonical_manifest['selected_modules'] == 14
    assert canonical_manifest['minimum_fresh_replays'] == 1
    assert canonical_manifest['required_fresh_modules'] == [ROOT_MODULE]
    assert canonical_manifest['endpoint_audits'] == 1
    assert canonical_manifest['cache_key_count_including_primary'] == 10
    assert canonical_manifest['existing_parent_workflow_count'] == 30
    assert canonical_manifest['existing_parent_workflows_trigger_new_branch'] == 0
    assert canonical_manifest['prerequisite_binding'] == binding
    git_elements = []
    for path, expected in sorted(prepared['added_paths'].items()):
        body = (final / 'payload' / safe_relative(path)).read_bytes()
        check(body, expected)
        preserve_output('candidate_payload/' + path, body)
        git_elements.append({'path': path, 'mode': '100644',
                             'type': 'blob', 'sha': expected['git_blob']})
    tree_inventory = {
        'schema': 'p196-whole174-inert-output-tree-inventory-v1',
        'status': 'OUTPUT_BYTES_ONLY_NO_TREE_CREATED_INDEPENDENT_REVIEW_REQUIRED',
        'base_commit': BASE, 'base_tree': BASE_TREE, 'expected_canonical_parent': BASE,
        'tree': None, 'tree_elements': git_elements, 'added_paths': prepared['added_paths'],
        'manifest': prepared['manifest'], 'manifest_path': prepared['manifest_path'],
        'all_added_paths_absent_from_parent': True,
        'computed_blob_identities_not_uploaded': True,
        'Git_object_mutations': 0, 'canonical_commits_created': 0, 'ref_mutations': 0}
    write_new(OUT / 'output_tree_inventory.json', encode(tree_inventory))
    durable_paths = {
        'accepted_parent.json': D / 'accepted_parent.json',
        'accepted_source_union.json': union_path,
        'component_acceptance_binding.json': D / 'component_acceptance_binding.json',
        'prepared_payload.json': final / 'prepared_payload.json',
        'actual_base_identity_audit.json': OUT / 'actual_base_identity_audit.json',
        'remote_preparation_authority.json': OUT / 'remote_preparation_authority.json',
        'source_union_dispatch.json': OUT / 'source_union_dispatch.json',
        'source_union_execution.json': OUT / 'source_union_execution.json',
        'source_union.log': OUT / 'source_union.log',
        'canonical_preparation_dispatch.json': OUT / 'canonical_preparation_dispatch.json',
        'canonical_preparation_execution.json': OUT / 'canonical_preparation_execution.json',
        'canonical_preparation.log': OUT / 'canonical_preparation.log',
        'output_tree_inventory.json': OUT / 'output_tree_inventory.json'}
    for label, path in durable_paths.items():
        preserve_output(label, path.read_bytes())
    output_inventory = {
        'schema': 'p196-whole174-remote-metadata-output-blobs-v1',
        'status': 'INERT_EXACT_OUTPUT_BYTES_RETAINED_NOT_UPLOADED_TO_GIT',
        'preparation_commit': source_commit, 'run_id': run_id,
        'output_blobs': output_blobs, 'unique_blob_count': len(emitted_blobs),
        'unique_blob_bytes': output_blob_bytes, 'tree_inventory': pin(OUT / 'output_tree_inventory.json'),
        'all_unique_output_bodies_retained_under_output_blobs': True,
        'all_unique_output_bodies_emitted_as_exact_utf8_chunks': True,
        'Git_object_mutations': 0}
    write_new(OUT / 'output_blob_inventory.json', encode(output_inventory))
    emit('output_blob_inventory.json', encode(output_inventory))
    assert len(steps) == len(dispatches) == 2
    assert all(step['status'] == 'PASS' and step['returncode'] == 0 for step in steps)
    receipt = {
        'schema': 'p196-whole174-remote-preparation-execution-v1',
        'status': 'PASS_EXACT_ACCEPTED_UNION_AND_INERT_CANONICAL_PAYLOAD_PREPARATION',
        'repository': REPOSITORY, 'preparation_commit': source_commit,
        'preparation_tree': git('rev-parse', 'HEAD^{tree}'),
        'canonical_parent': BASE, 'canonical_parent_tree': BASE_TREE,
        'run_id': run_id, 'run_attempt': 1, 'job_label': os.environ['GITHUB_JOB'],
        'context': identity(context_raw), 'input_manifest': identity(input_raw),
        'static_mapping': STATIC_MAP, 'authority': authority_pin, 'steps': steps,
        'dispatches': dispatches, 'source_union': pin(union_path),
        'component_acceptance_binding': pin(D / 'component_acceptance_binding.json'),
        'prepared_payload': pin(final / 'prepared_payload.json'),
        'candidate_manifest': prepared['manifest'], 'candidate_tree': None,
        'output_blob_inventory': pin(OUT / 'output_blob_inventory.json'),
        'output_tree_inventory': pin(OUT / 'output_tree_inventory.json'),
        'computed_blob_identities_not_uploaded': True,
        'source_union_invocations_this_runner': 1, 'canonical_preparer_invocations_this_runner': 1,
        'physical_context': 'Fresh isolated GitHub runner; not the disconnected original workspace.',
        'local_preparation_disabled': True, 'automatic_retry_forbidden': True,
        'canonical_gate_invocations': 0, 'compiler_invocations': 0,
        'validator_invocations': 0, 'original_queries': 0, 'Git_object_mutations': 0,
        'canonical_commits_created': 0, 'ref_mutations': 0, 'main_branch_mutations': 0,
        'independent_output_and_canonical_controls_review_required': True,
        'P196_status': 'UNRESOLVED'}

except BaseException as error:
    failure = {
        'schema': 'p196-whole174-remote-preparation-failure-v1',
        'status': 'FAILED_OR_INTERRUPTED_NO_AUTOMATIC_RETRY',
        'stage': stage, 'error_type': type(error).__name__, 'message': str(error),
        'traceback': traceback.format_exc(), 'preparation_commit': source_commit,
        'run_id': run_id, 'authority': authority_pin, 'dispatches': dispatches,
        'steps': steps, 'output_blobs_retained_so_far': output_blobs,
        'any_dispatched_child_without_completed_execution_is_unknown': True,
        'local_preparation_disabled': True, 'automatic_retry_forbidden': True,
        'canonical_gate_invocations': 0, 'compiler_invocations': 0,
        'validator_invocations': 0, 'original_queries': 0,
        'Git_object_mutations': 0, 'canonical_commits_created': 0, 'ref_mutations': 0}
    write_new(OUT / 'failure.json', encode(failure))
    emit('failure.json', encode(failure))
    raise
finally:
    if D.exists():
        try:
            assert not any(path.is_symlink() for path in D.rglob('*'))
            shutil.copytree(D, OUT / 'working_snapshot')
            snapshot = {}
            for path in sorted((OUT / 'working_snapshot').rglob('*')):
                if path.is_file():
                    relative = path.relative_to(OUT / 'working_snapshot').as_posix()
                    snapshot[relative] = identity(path.read_bytes())
                    check((D / relative).read_bytes(), snapshot[relative])
            assert set(snapshot) == {path.relative_to(D).as_posix()
                                     for path in D.rglob('*') if path.is_file()}
            if receipt is not None:
                assert 'ci/final/payload/.github/workflows/research-d64b-whole174-exclusion.yml' in snapshot
            snapshot_record = {
                'schema': 'p196-whole174-preparation-retention-snapshot-v1',
                'status': 'PASS_EXACT_COMPLETE_OR_PARTIAL_WORKING_COPY',
                'includes_hidden_paths': True, 'files': snapshot,
                'file_count': len(snapshot), 'bytes': sum(row['bytes'] for row in snapshot.values()),
                'input_blobs_retained_separately_with_complete_physical_mapping': True}
            write_new(OUT / 'working_snapshot_inventory.json', encode(snapshot_record))
            snapshot_pin = pin(OUT / 'working_snapshot_inventory.json')
        except BaseException as snapshot_error:
            snapshot_failure = {
                'status': 'RETENTION_SNAPSHOT_INCOMPLETE_NO_RETRY',
                'error_type': type(snapshot_error).__name__, 'message': str(snapshot_error),
                'stage': stage, 'dispatches': dispatches, 'steps': steps}
            write_new(OUT / 'snapshot_failure.json', encode(snapshot_failure))
            emit('snapshot_failure.json', encode(snapshot_failure))
            raise

assert receipt is not None and snapshot_pin is not None
receipt['working_snapshot_inventory'] = snapshot_pin
receipt['elapsed_seconds'] = time.monotonic() - started
receipt_raw = encode(receipt)
write_new(OUT / 'remote_execution.json', receipt_raw)
emit('remote_execution.json', receipt_raw)
print('WHOLE174_PREPARATION_COMPLETE ' + json.dumps({
    'execution': identity(receipt_raw), 'output_blob_inventory': receipt['output_blob_inventory'],
    'output_tree_inventory': receipt['output_tree_inventory'],
    'candidate_manifest': receipt['candidate_manifest'], 'candidate_tree': None,
    'no_Git_object_or_ref_mutations': True}), flush=True)
