"""Recover completed metadata outputs from the retained ZIP; never rerun a producer."""
from pathlib import Path, PurePosixPath
import base64, hashlib, io, json, os, resource, stat, subprocess, sys
import urllib.error, urllib.parse, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
BRANCH = 'research/d64b-whole17415-preparation-output-recovery'
PARENT = 'dca87970e27ee5b4d6a2948f6de1a586bef57675'
RUN = 51744844985
ARTIFACT = 17831903124
SIZE = 3754925
DIGEST = 'a7c5a12c6b4348bd9fcb4280909522382fd65988d022c2da64a761cb95005c95'
OUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-whole17415-preparation-output-recovery'
resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
resource.setrlimit(resource.RLIMIT_CPU, (60, 60))
API = 'https://api.github.com/repos/' + REPO + '/'
HEADERS = {'Authorization': 'Bearer ' + os.environ['GH_TOKEN'],
           'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28'}

def identity(body):
    return {'bytes': len(body), 'sha256': hashlib.sha256(body).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(body)).encode() + b'\0' + body).hexdigest()}

def encode(doc):
    return (json.dumps(doc, indent=2, ensure_ascii=False) + '\n').encode()

def save(path, body):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        assert stream.write(body) == len(body)
        stream.flush()
        os.fsync(stream.fileno())

def get_json(relative):
    assert relative == 'actions/artifacts/' + str(ARTIFACT) or (
        relative.startswith('git/blobs/') and len(relative.removeprefix('git/blobs/')) == 40)
    with urllib.request.urlopen(urllib.request.Request(API + relative, headers=HEADERS), timeout=60) as response:
        body = response.read(8 * 1024**2 + 1)
        assert len(body) <= 8 * 1024**2
    return json.loads(body)

def persist_blob(name, body):
    expected = identity(body)
    data = json.dumps({'content': body.decode('utf-8'), 'encoding': 'utf-8'},
                      ensure_ascii=False).encode()
    request = urllib.request.Request(API + 'git/blobs', data=data, method='POST',
        headers={**HEADERS, 'Content-Type': 'application/json'})
    with urllib.request.urlopen(request, timeout=60) as response:
        made = json.load(response)
    assert made['sha'] == expected['git_blob'], name
    actual = get_json('git/blobs/' + made['sha'])
    assert actual['encoding'] == 'base64'
    assert base64.b64decode(actual['content']) == body, name
    print('RECOVERED_PREPARATION_BLOB ' + json.dumps({'name': name, **expected}), flush=True)
    return expected

assert os.environ['GITHUB_REPOSITORY'] == REPO
assert os.environ['GITHUB_EVENT_NAME'] == 'push'
assert os.environ['GITHUB_REF'] == 'refs/heads/' + BRANCH
assert os.environ['GITHUB_RUN_ATTEMPT'] == '1'
assert hashlib.sha256(Path(__file__).read_bytes()).hexdigest() == sys.argv[1]
assert subprocess.check_output(['git', 'show', '-s', '--format=%P', 'HEAD']).decode().split() == [PARENT]
assert not OUT.exists()
OUT.mkdir()
save(OUT / 'reader.py.txt', Path(__file__).read_bytes())
intent = {'status': 'READ_EXISTING_COMPLETED_METADATA_OUTPUTS_ONLY',
    'run_id': int(os.environ['GITHUB_RUN_ID']), 'source_commit': os.environ['GITHUB_SHA'],
    'original_run_id': RUN, 'original_artifact_id': ARTIFACT,
    'reader': identity(Path(__file__).read_bytes()), 'producer_invocations': 0,
    'compiler_invocations': 0, 'acceptance_validator_invocations': 0,
    'original_queries': 0, 'tree_or_commit_or_ref_mutations': 0}
save(OUT / 'recovery_intent.json', encode(intent))

metadata = get_json('actions/artifacts/' + str(ARTIFACT))
assert metadata['id'] == ARTIFACT and metadata['size_in_bytes'] == SIZE
assert metadata['digest'] == 'sha256:' + DIGEST and not metadata['expired']
assert metadata['workflow_run']['id'] == RUN and metadata['workflow_run']['head_sha'] == PARENT
save(OUT / 'original_artifact_metadata.json', encode(metadata))

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

try:
    urllib.request.build_opener(NoRedirect).open(
        urllib.request.Request(API + 'actions/artifacts/' + str(ARTIFACT) + '/zip',
                               headers=HEADERS), timeout=60)
    raise AssertionError('Expected archive redirect')
except urllib.error.HTTPError as error:
    assert error.code in (301, 302, 303, 307, 308)
    url = error.headers['Location']
parts = urllib.parse.urlsplit(url)
assert parts.scheme == 'https' and parts.hostname
assert parts.hostname.endswith(('.blob.core.windows.net', '.amazonaws.com', '.githubusercontent.com'))
with urllib.request.urlopen(urllib.request.Request(url), timeout=60) as response:
    archive = response.read(SIZE + 1)
assert len(archive) == SIZE and hashlib.sha256(archive).hexdigest() == DIGEST
save(OUT / 'original_artifact.zip', archive)

wanted = [
    'adoption.log', 'adoption_execution.json', 'canonical_preparation.log',
    'canonical_preparation_execution.json', 'failure.json',
    'remote_preparation_authority.json', 'actual_base_identity_audit.json',
    'working_snapshot/accepted_whole14_adoption_intent.json',
    'working_snapshot/accepted_whole14_adoption_receipt.json',
    'working_snapshot/component_acceptance_binding.json',
    'working_snapshot/prospective_source_union.json',
    'working_snapshot/prospective_parent_source_readback.json',
    'working_snapshot/ci/final/prepared_payload.json']
records = {}
selected = {}
with zipfile.ZipFile(io.BytesIO(archive)) as z:
    infos = z.infolist()
    assert len(infos) == 875 and len({x.filename for x in infos}) == 875
    assert sum(x.file_size for x in infos) <= 64 * 1024**2
    for item in infos:
        path = PurePosixPath(item.filename)
        assert not path.is_absolute() and all(p not in ('.', '..') for p in path.parts)
        assert '\\' not in item.filename and not item.is_dir()
        assert not stat.S_ISLNK(item.external_attr >> 16) and not (item.flag_bits & 1)
        assert item.file_size <= 4 * 1024**2
        body = z.read(item)
        records[item.filename] = identity(body)
        if item.filename in wanted:
            selected[item.filename] = body
            save(OUT / 'selected' / item.filename, body)
    assert z.testzip() is None
    assert set(selected) == set(wanted)
    assert records['input_manifest.json']['git_blob'] == '1d35a8a6d25d6b959392c1805cfd28c0ef86ed8b'
    assert records['input_manifest.json']['sha256'] == 'a9b6a2ac4e3a289a8d62e11374a39e4530f0c2276d541c72b27ec7d4b256fb65'
    prepared = json.loads(selected['working_snapshot/ci/final/prepared_payload.json'])
    assert prepared['status'] == 'INERT_INDEPENDENT_CONTROLS_REVIEW_REQUIRED'
    assert prepared['manifest']['git_blob'] == '109f038156421ac48ecc8d83e099da9f329a2281'
    assert prepared['expected_counts'] == {
        'closure': 312, 'baseline': 194, 'selected': 118, 'minimum_fresh': 3, 'audits': 4}
    assert len(prepared['added_paths']) == 188
    assert sum(path.endswith('.lean') for path in prepared['added_paths']) == 118
    for path, expected in prepared['physical_payload_paths'].items():
        actual = records['working_snapshot/ci/final/payload/' + path]
        assert actual == expected, path
    for path, expected in prepared['added_paths'].items():
        assert prepared['physical_payload_paths'][path] == expected, path
    adoption = json.loads(selected['adoption_execution.json'])
    preparation = json.loads(selected['canonical_preparation_execution.json'])
    assert adoption['returncode'] == preparation['returncode'] == 0
    assert records['adoption.log']['sha256'] == adoption['log']['sha256']
    assert records['canonical_preparation.log']['sha256'] == preparation['log']['sha256']
    receipt = json.loads(selected['working_snapshot/accepted_whole14_adoption_receipt.json'])
    assert receipt['status'] == 'PASS_FULL175_ACCEPTED_COMPONENT_REBIND'
    assert records['working_snapshot/accepted_whole14_adoption_receipt.json']['git_blob'] == '524bd77faa382b3851db28b10b882a809bc8b62a'
    failure = json.loads(selected['failure.json'])
    assert failure['stage'] == 'both-exact-metadata-producers-completed'
    assert failure['error_type'] == 'HTTPError' and failure['message'] == 'HTTP Error 403: Forbidden'
    assert failure['candidate_tree'] is None

published = {}
for name in wanted:
    published[name] = persist_blob(name, selected[name])
result = {'schema': 'p196-whole15-existing-completed-output-recovery-v1',
    'status': 'PASS_READ_ONLY_OUTPUT_RECOVERY_NOT_CANONICAL_ACCEPTANCE',
    'original_run_id': RUN, 'original_source_commit': PARENT,
    'original_artifact': {'id': ARTIFACT, **identity(archive)},
    'recovery_run_id': int(os.environ['GITHUB_RUN_ID']),
    'recovery_source_commit': os.environ['GITHUB_SHA'],
    'reader': identity(Path(__file__).read_bytes()), 'intent': identity(encode(intent)),
    'member_count': len(records), 'members': records, 'recovered_files': published,
    'physical_payload_files_checked': len(prepared['physical_payload_paths']),
    'added_payload_files_checked': len(prepared['added_paths']),
    'original_adopter_returncode': adoption['returncode'],
    'original_canonical_preparer_returncode': preparation['returncode'],
    'original_persistence_failure_retained': identity(selected['failure.json']),
    'producer_invocations_this_recovery': 0, 'compiler_invocations': 0,
    'acceptance_validator_invocations': 0, 'original_queries': 0,
    'tree_or_commit_or_ref_mutations': 0,
    'local_preparation_disabled': True,
    'qualification': 'Existing exact artifact bytes were read and preserved as immutable blobs. Neither producer was invoked. The original HTTP403 tree-persistence failure remains historical; independent output and canonical-controls reviews remain required.'}
body = encode(result)
save(OUT / 'recovery_receipt.json', body)
pin = persist_blob('recovery_receipt.json', body)
print('PREPARATION_OUTPUT_RECOVERY_COMPLETE ' + json.dumps({
    'receipt': pin, 'recovered_files': published, 'member_count': len(records),
    'physical_payload_files_checked': result['physical_payload_files_checked']}), flush=True)
