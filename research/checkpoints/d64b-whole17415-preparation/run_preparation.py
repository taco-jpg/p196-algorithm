"""Run only the reviewed metadata adopter and canonical payload preparer.
The context is a fresh GitHub runner. No Lean, validator, discovery, or query runs.
Only inert Git blobs and a tree are written; no commit, ref, issue, or main write.
"""
from pathlib import Path, PurePosixPath
import argparse, base64, hashlib, json, os, re, resource, shutil
import subprocess, sys, time, traceback, urllib.request

REPOSITORY = 'taco-jpg/p196-algorithm'
CONTROL = 'research/checkpoints/d64b-whole17415-preparation'
EXPECTED_BRANCH = 'research/d64b-whole17415-preparation-repair02'
BASE = 'a50c5578d71842486a329eb7fda0bd1f6ff93907'
BASE_TREE = 'b97eab952d7e588556a621f23b7c23aa0927ae84'
PREPARATION_PARENT = '9c5084ecc616f3821c9a4fa04ca500cacb27a639'
PREPARATION_PARENT_TREE = 'f6db78bc871d13e2009a6715300f11fc5f270cdb'
D = Path('/workspace/library-files/.scratch-d64b-whole17415-exclusion')
GIT_WORK = Path(os.environ['GITHUB_WORKSPACE']).resolve()
OUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-whole17415-preparation'
HEX = re.compile(r'[0-9a-f]{40}\Z')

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

parser = argparse.ArgumentParser()
parser.add_argument('--context-sha256', required=True)
args = parser.parse_args()
assert re.fullmatch('[0-9a-f]{64}', args.context_sha256)
context_path = GIT_WORK / CONTROL / 'execution_context.json'
context_raw = context_path.read_bytes()
assert hashlib.sha256(context_raw).hexdigest() == args.context_sha256
context = json.loads(context_raw)
assert context['schema'] == 'p196-whole15-github-runner-preparation-context-v1'
assert context['repository'] == REPOSITORY
assert context['branch'] == EXPECTED_BRANCH
assert context['canonical_base'] == BASE and context['canonical_base_tree'] == BASE_TREE
assert context['preparation_parent'] == PREPARATION_PARENT
assert context['preparation_parent_tree'] == PREPARATION_PARENT_TREE
assert context['local_preparation_disabled_after_remote_activation'] is True
assert context['adopter']['git_blob'] == '34b97bc16ef32061a90a2402954b9e764e9e517b'
assert context['canonical_preparer']['git_blob'] == '7a07af9970deef860e84db95b20afc521a5b0d6e'
check(Path(__file__).read_bytes(), context['wrapper'])
assert os.environ['GITHUB_REPOSITORY'] == REPOSITORY
assert os.environ['GITHUB_EVENT_NAME'] == 'push'
assert os.environ['GITHUB_REF'] == 'refs/heads/' + EXPECTED_BRANCH
assert os.environ['GITHUB_RUN_ATTEMPT'] == '1'
source_commit = os.environ['GITHUB_SHA']
assert HEX.fullmatch(source_commit)
assert git('rev-parse', 'HEAD') == source_commit
assert git('show', '-s', '--format=%P', 'HEAD').split() == [PREPARATION_PARENT]
assert git('rev-parse', PREPARATION_PARENT + '^{tree}') == PREPARATION_PARENT_TREE
assert git('show', '-s', '--format=%P', PREPARATION_PARENT).split() == [BASE]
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

def api(method, relative, data=None):
    allowed = (
        method == 'POST' and relative in ['git/blobs', 'git/trees']
        or method == 'GET' and re.fullmatch(r'git/blobs/[0-9a-f]{40}', relative)
        or method == 'GET' and re.fullmatch(r'actions/runs/[0-9]+', relative)
        or method == 'GET' and relative == 'actions/runs?head_sha=' + source_commit + '&event=push&per_page=100')
    assert allowed, (method, relative)
    body = None if data is None else json.dumps(data, ensure_ascii=False).encode()
    request = urllib.request.Request(api_root + relative, data=body, method=method,
        headers={'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
                 'X-GitHub-Api-Version': '2022-11-28', 'Content-Type': 'application/json'})
    with urllib.request.urlopen(request, timeout=60) as response:
        result = response.read(32 * 1024**2 + 1)
        assert len(result) <= 32 * 1024**2
    return json.loads(result)

published = {}
def persist_blob(label, body):
    expected = identity(body)
    made = api('POST', 'git/blobs', {'content': body.decode('utf-8'), 'encoding': 'utf-8'})
    assert made['sha'] == expected['git_blob'], label
    back = api('GET', 'git/blobs/' + made['sha'])
    assert back['encoding'] == 'base64'
    decoded = base64.b64decode(back['content'])
    assert decoded == body and back['sha'] == expected['git_blob'], label
    published[label] = expected
    print('PREPARATION_BLOB ' + json.dumps({'label': label, **expected}), flush=True)
    return expected

stage = 'checked-context-before-inputs'
steps = []
started = time.monotonic()
authority_pin = None
candidate_tree = None
try:
    actual_run = api('GET', 'actions/runs/' + str(run_id))
    assert actual_run['head_sha'] == source_commit
    assert actual_run['event'] == 'push' and actual_run['run_attempt'] == 1
    assert actual_run['head_branch'] == EXPECTED_BRANCH
    all_runs = api('GET', 'actions/runs?head_sha=' + source_commit + '&event=push&per_page=100')
    assert all_runs['total_count'] == 1
    assert [row['id'] for row in all_runs['workflow_runs']] == [run_id]
    write_new(OUT / 'actual_workflow_run.json', encode(actual_run))

    input_path = GIT_WORK / CONTROL / 'input_manifest.json'
    input_raw = input_path.read_bytes()
    check(input_raw, context['input_manifest'])
    manifest = json.loads(input_raw)
    assert manifest['schema'] == 'p196-whole15-remote-preparation-inputs-v1'
    assert manifest['repository'] == REPOSITORY
    entries = manifest['physical_files']
    unique = manifest['unique_blobs']
    assert len(entries) == context['input_physical_file_count']
    assert len(unique) == context['unique_input_blob_count']
    assert sum(row['bytes'] for row in entries.values()) == context['input_physical_bytes']
    assert sum(row['bytes'] for row in entries.values()) < 16 * 1024**2
    assert set(unique) == {row['git_blob'] for row in entries.values()}
    forbidden = [
        D / 'accepted_whole14_adoption_intent.json',
        D / 'accepted_whole14_adoption_receipt.json',
        D / 'accepted_whole14_adoption_failure.json',
        D / 'component_acceptance_binding.json',
        D / 'history/before_accepted_whole14_adoption',
        D / 'ci/final',
        D / 'remote_preparation_authority.json']
    assert all(not p.exists() for p in forbidden)
    raw_inputs = {}
    for blob, row in unique.items():
        assert HEX.fullmatch(blob)
        relative = CONTROL + '/inputs/' + blob + '.txt'
        assert row['repository_path'] == relative
        body = (GIT_WORK / relative).read_bytes()
        check(body, row)
        assert git('rev-parse', 'HEAD:' + relative) == blob
        raw_inputs[blob] = body
    for absolute, row in entries.items():
        path = Path(absolute)
        parsed = PurePosixPath(absolute)
        assert parsed.is_absolute() and '..' not in parsed.parts
        assert str(parsed) == absolute and absolute.startswith('/workspace/')
        assert row['path'] == absolute
        assert not any(path == p or p in path.parents for p in forbidden)
        assert not path.exists()
        write_new(path, raw_inputs[row['git_blob']])
        check(path.read_bytes(), row)
    assert all(not p.exists() for p in forbidden)
    write_new(OUT / 'input_manifest.json', input_raw)
    shutil.copytree(GIT_WORK / CONTROL / 'inputs', OUT / 'input_blobs')
    check((D / 'adopt_accepted_whole14.py').read_bytes(), context['adopter'])
    check((D / 'prepare_canonical.py').read_bytes(), context['canonical_preparer'])
    check((D / 'independent_adopter_source_review.json').read_bytes(), context['adopter_source_review'])
    check((D / 'accepted_whole14_inputs.json').read_bytes(), context['accepted_whole14_inputs'])
    check((D / 'remote_recovery/opaque_evidence_input_rebind_independent_review.json').read_bytes(),
          context['opaque_input_rebind_review'])

    prior_failure_path = D / 'remote_recovery/preparation_attempt01/actual_failure_history.json'
    check(prior_failure_path.read_bytes(), context['prior_failed_remote_preparation'])
    prior_failure = read_json(prior_failure_path)
    assert prior_failure['source_commit'] == PREPARATION_PARENT
    assert prior_failure['source_tree'] == PREPARATION_PARENT_TREE
    assert prior_failure['adopter_stopped_before_its_intent'] is True
    assert all(value is None for value in prior_failure['adopter_output_presence'].values())
    assert prior_failure['prior_canonical_preparer_invocations'] == 0
    assert prior_failure['local_preparation_disabled'] is True

    base_entries = {}
    for line in git('ls-tree', '-r', '--full-tree', BASE).splitlines():
        meta, path = line.split('\t', 1)
        mode, kind, sha = meta.split()
        base_entries[path] = {'mode': mode, 'type': kind, 'sha': sha}
    union = read_json(D / 'prospective_source_union.json')
    parent = read_json(D / 'prospective_parent_source_readback.json')
    controls = read_json(D / 'prospective_parent_control_readback.json')
    assert parent['base_commit'] == controls['base_commit'] == BASE
    assert parent['base_tree'] == controls['base_tree'] == BASE_TREE
    actual_rows = []
    for row in parent['rows']:
        path = union['modules'][row['module']]['path']
        actual = base_entries.get(path)
        if row['present_exactly']:
            assert actual and actual['type'] == 'blob' and actual['mode'] == '100644'
            assert actual['sha'] == row['actual_parent_entry']['sha']
            assert actual['sha'] == union['modules'][row['module']]['git_blob']
        else:
            assert actual is None and row['actual_parent_entry'] is None
        actual_rows.append({'module': row['module'], 'path': path, 'actual': actual})
    assert len(actual_rows) == 312
    assert sum(row['actual'] is not None for row in actual_rows) == 194
    for path, row in controls['actual_path_identities'].items():
        assert base_entries[path]['sha'] == row['sha'], path
    parent_audit = {'status': 'PASS_FRESH_ACTUAL_PINNED_BASE_IDENTITIES',
        'base_commit': BASE, 'base_tree': BASE_TREE, 'sources': actual_rows,
        'actual_control_paths': controls['actual_path_identities']}
    write_new(OUT / 'actual_base_identity_audit.json', encode(parent_audit))

    authority = {'schema': 'p196-whole15-remote-preparation-authority-v1',
        'status': 'REMOTE_METADATA_PREPARATION_STARTED_ONCE_LOCAL_PREPARATION_DISABLED',
        'repository': REPOSITORY, 'preparation_commit': source_commit,
        'preparation_tree': git('rev-parse', 'HEAD^{tree}'), 'immediate_parent': PREPARATION_PARENT,
        'run_id': run_id, 'run_attempt': 1, 'job_label': os.environ['GITHUB_JOB'],
        'context': identity(context_raw), 'inputs': identity(input_raw),
        'adopter': context['adopter'], 'canonical_preparer': context['canonical_preparer'],
        'adopter_source_review': context['adopter_source_review'],
        'known_local_preintent_failure': context['known_local_preintent_failure'],
        'prior_failed_remote_preparation': context['prior_failed_remote_preparation'],
        'local_preparation_disabled': True, 'automatic_retry_forbidden': True,
        'compiler_invocations': 0, 'validator_invocations': 0, 'original_queries': 0,
        'canonical_ref_mutations': 0}
    authority_raw = encode(authority)
    write_new(OUT / 'remote_preparation_authority.json', authority_raw)
    write_new(D / 'remote_preparation_authority.json', authority_raw)
    authority_pin = persist_blob('remote_preparation_authority.json', authority_raw)
    stage = 'remote-authority-persisted-before-adopter'

    child_env = {k: v for k, v in os.environ.items()
                 if k not in ['GH_TOKEN', 'GITHUB_TOKEN', 'INPUT_GITHUB_TOKEN']}
    for label, name in [('adoption', 'adopt_accepted_whole14.py'),
                        ('canonical_preparation', 'prepare_canonical.py')]:
        stage = 'running-' + label
        command = [sys.executable, str(D / name)]
        before = time.monotonic()
        try:
            done = subprocess.run(command, cwd=D, env=child_env,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                timeout=180, preexec_fn=limits)
            log = done.stdout
            step = {'label': label, 'command': command, 'returncode': done.returncode,
                    'elapsed_seconds': time.monotonic() - before}
        except subprocess.TimeoutExpired as error:
            log = error.stdout or b''
            step = {'label': label, 'command': command, 'returncode': None,
                    'timeout_seconds': 180, 'status': 'UNKNOWN_INTERRUPTED_NO_RETRY'}
            write_new(OUT / (label + '.log'), log)
            write_new(OUT / (label + '_execution.json'), encode(step))
            steps.append(step)
            print('PREPARATION_CHILD_OUTPUT ' + json.dumps({'label': label,
                'execution': step, 'log_utf8': log.decode('utf-8', errors='replace')}), flush=True)
            raise
        write_new(OUT / (label + '.log'), log)
        step['log'] = pin(OUT / (label + '.log'))
        write_new(OUT / (label + '_execution.json'), encode(step))
        steps.append(step)
        print('PREPARATION_CHILD_OUTPUT ' + json.dumps({'label': label,
            'execution': step, 'log_utf8': log.decode('utf-8', errors='replace')}), flush=True)
        assert done.returncode == 0, (label, done.returncode)
        if label == 'adoption':
            adoption = read_json(D / 'accepted_whole14_adoption_receipt.json')
            assert adoption['status'] == 'PASS_FULL175_ACCEPTED_COMPONENT_REBIND'
            assert adoption['counts'] == {'whole14_sources': 175, 'union': 312,
                                         'baseline': 194, 'selected': 118, 'new_math': 3}
            assert {x['module'] for x in adoption['changed_sources']} == {
                'P196.N228ClosingPrefix17415.FourteenSuffix',
                'P196.N228ClosingPrefix17415.FourthFourteenFifthNine'}
            assert not (D / 'ci/final').exists()

    stage = 'both-exact-metadata-producers-completed'
    final = D / 'ci/final'
    prepared = read_json(final / 'prepared_payload.json')
    assert prepared['status'] == 'INERT_INDEPENDENT_CONTROLS_REVIEW_REQUIRED'
    assert prepared['base_commit'] == prepared['expected_parent'] == BASE
    assert prepared['base_tree'] == BASE_TREE
    assert prepared['expected_counts'] == {
        'closure': 312, 'baseline': 194, 'selected': 118, 'minimum_fresh': 3, 'audits': 4}
    assert prepared['proof_source_bytes_unchanged_from_union'] is True
    assert len([p for p in prepared['added_paths'] if p.endswith('.lean')]) == 118
    assert all(path not in base_entries for path in prepared['added_paths'])
    for path, expected in prepared['physical_payload_paths'].items():
        check((final / 'payload' / path).read_bytes(), expected)
    git_elements = []
    known_objects = set(unique)
    for path, expected in sorted(prepared['added_paths'].items()):
        body = (final / 'payload' / path).read_bytes()
        check(body, expected)
        if expected['git_blob'] not in known_objects:
            persist_blob('candidate_payload/' + path, body)
            known_objects.add(expected['git_blob'])
        git_elements.append({'path': path, 'mode': '100644',
                             'type': 'blob', 'sha': expected['git_blob']})
    tree = api('POST', 'git/trees', {'base_tree': BASE_TREE, 'tree': git_elements})
    candidate_tree = tree['sha']
    assert HEX.fullmatch(candidate_tree)
    write_new(OUT / 'candidate_tree.json', encode({
        'schema': 'p196-inert-whole15-prepared-tree-v1',
        'status': 'INERT_TREE_ONLY_INDEPENDENT_CONTROLS_AND_CANONICAL_GATE_REQUIRED',
        'tree': candidate_tree, 'base_tree': BASE_TREE, 'canonical_parent': BASE,
        'added_paths': prepared['added_paths'], 'manifest': prepared['manifest'],
        'compiler_invocations': 0, 'canonical_ref_mutations': 0}))

    durable_paths = {
        'accepted_whole14_adoption_intent.json': D / 'accepted_whole14_adoption_intent.json',
        'accepted_whole14_adoption_receipt.json': D / 'accepted_whole14_adoption_receipt.json',
        'component_acceptance_binding.json': D / 'component_acceptance_binding.json',
        'prospective_source_union.json': D / 'prospective_source_union.json',
        'prospective_parent_source_readback.json': D / 'prospective_parent_source_readback.json',
        'prepared_payload.json': final / 'prepared_payload.json',
        'actual_base_identity_audit.json': OUT / 'actual_base_identity_audit.json',
        'adoption.log': OUT / 'adoption.log',
        'adoption_execution.json': OUT / 'adoption_execution.json',
        'canonical_preparation.log': OUT / 'canonical_preparation.log',
        'canonical_preparation_execution.json': OUT / 'canonical_preparation_execution.json',
        'candidate_tree.json': OUT / 'candidate_tree.json'}
    for name, path in durable_paths.items():
        persist_blob(name, path.read_bytes())
    receipt = {'schema': 'p196-whole15-remote-preparation-execution-v1',
        'status': 'PASS_EXACT_ADOPTION_AND_CANONICAL_PAYLOAD_PREPARATION',
        'repository': REPOSITORY, 'preparation_commit': source_commit,
        'preparation_tree': git('rev-parse', 'HEAD^{tree}'), 'preparation_parent': PREPARATION_PARENT,
        'run_id': run_id, 'run_attempt': 1, 'job_label': os.environ['GITHUB_JOB'],
        'context': identity(context_raw), 'input_manifest': identity(input_raw),
        'authority': authority_pin, 'steps': steps,
        'actual_base_identity_audit': pin(OUT / 'actual_base_identity_audit.json'),
        'candidate_tree': candidate_tree, 'candidate_parent': BASE,
        'candidate_manifest': prepared['manifest'], 'output_blobs': published,
        'elapsed_seconds': time.monotonic() - started,
        'physical_context': 'Fresh GitHub runner staging, not the disconnected original workspace.',
        'local_preparation_disabled': True, 'automatic_retry_forbidden': True,
        'adopter_invocations_this_runner': 1, 'canonical_preparer_invocations_this_runner': 1,
        'retained_prior_local_preintent_failure': context['known_local_preintent_failure'],
        'retained_prior_remote_preparation_failure': context['prior_failed_remote_preparation'],
        'canonical_gate_invocations': 0, 'compiler_invocations': 0,
        'validator_invocations': 0, 'original_queries': 0,
        'canonical_commits_created': 0, 'ref_mutations': 0, 'main_branch_mutations': 0,
        'independent_output_and_canonical_controls_review_required': True}
    receipt_raw = encode(receipt)
    write_new(OUT / 'remote_execution.json', receipt_raw)
    receipt_pin = persist_blob('remote_execution.json', receipt_raw)
    print('WHOLE15_PREPARATION_COMPLETE ' + json.dumps({
        'execution': receipt_pin, 'candidate_tree': candidate_tree,
        'candidate_manifest': prepared['manifest']}), flush=True)
except BaseException as error:
    failure = {'schema': 'p196-whole15-remote-preparation-failure-v1',
        'status': 'FAILED_OR_INTERRUPTED_NO_AUTOMATIC_RETRY',
        'stage': stage, 'error_type': type(error).__name__, 'message': str(error),
        'traceback': traceback.format_exc(), 'preparation_commit': source_commit,
        'run_id': run_id, 'authority': authority_pin, 'steps': steps,
        'candidate_tree': candidate_tree, 'published_objects': published,
        'local_preparation_disabled': True,
        'canonical_gate_invocations': 0, 'compiler_invocations': 0, 'original_queries': 0}
    write_new(OUT / 'failure.json', encode(failure))
    print('WHOLE15_PREPARATION_FAILED ' + json.dumps({
        'stage': stage, 'error_type': type(error).__name__, 'message': str(error)}), flush=True)
    raise
finally:
    if D.exists():
        assert not any(p.is_symlink() for p in D.rglob('*'))
        shutil.copytree(D, OUT / 'working_snapshot')
