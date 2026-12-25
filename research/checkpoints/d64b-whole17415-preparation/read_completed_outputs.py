"""Read the retained output-recovery archive; emit exact existing bytes, never execute producers."""
from pathlib import Path, PurePosixPath
import base64, hashlib, io, json, os, resource, stat, subprocess, sys
import urllib.error, urllib.parse, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
BRANCH = 'research/d64b-whole17415-preparation-output-recovery-repair02'
PARENT = '880c4d0e6e4c0e7465f089f1af67a1ac4318523a'
RUN = 51745674479
ARTIFACT = 17831569764
SIZE = 3746857
DIGEST = 'b7930b01173d3edcb48435dbfaee6e059b883b83e01a9a2d6d9e2ed1c15c005e'
ORIGINAL_RUN = 51744844985
ORIGINAL_COMMIT = 'dca87970e27ee5b4d6a2948f6de1a586bef57675'
ORIGINAL_ARTIFACT = 17831903124
ORIGINAL_SIZE = 3754925
ORIGINAL_DIGEST = 'a7c5a12c6b4348bd9fcb4280909522382fd65988d022c2da64a761cb95005c95'
HIDDEN_WORKFLOW = '.github/workflows/research-d64b-whole17415-forced16.yml'
HIDDEN_WORKFLOW_GIT = '297bf7155c5d48450161c9ce8552668ca7f1f9bc'
OUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-whole17415-preparation-output-recovery-repair02'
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

emitted_bytes = 0
def emit_existing(name, body):
    global emitted_bytes
    encoded = base64.b64encode(body).decode('ascii')
    emitted_bytes += len(encoded)
    assert emitted_bytes <= 4 * 1024**2
    chunks = [encoded[i:i+12000] for i in range(0, len(encoded), 12000)]
    pin = identity(body)
    print('RECOVERED_EXISTING_FILE_HEADER ' + json.dumps({
        'name': name, **pin, 'chunk_count': len(chunks)}), flush=True)
    for i, chunk in enumerate(chunks):
        print('RECOVERED_EXISTING_FILE_CHUNK ' + json.dumps({
            'name': name, 'index': i, 'data_base64': chunk}), flush=True)
    return pin

def safe_inventory(body):
    found = {}
    with zipfile.ZipFile(io.BytesIO(body)) as z:
        infos = z.infolist()
        assert len(infos) == len({x.filename for x in infos})
        assert sum(x.file_size for x in infos) <= 64 * 1024**2
        for item in infos:
            path = PurePosixPath(item.filename)
            assert not path.is_absolute() and all(p not in ('.', '..') for p in path.parts)
            assert '\\' not in item.filename and not item.is_dir()
            assert not stat.S_ISLNK(item.external_attr >> 16) and not (item.flag_bits & 1)
            assert item.file_size <= 4 * 1024**2
            found[item.filename] = z.read(item)
        assert z.testzip() is None
    return found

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
    'retention_run_id': RUN, 'retention_artifact_id': ARTIFACT,
    'original_run_id': ORIGINAL_RUN, 'original_artifact_id': ORIGINAL_ARTIFACT,
    'reader': identity(Path(__file__).read_bytes()), 'producer_invocations': 0,
    'compiler_invocations': 0, 'acceptance_validator_invocations': 0,
    'original_queries': 0, 'tree_or_commit_or_ref_mutations': 0, 'git_blob_mutations': 0}
save(OUT / 'recovery_intent.json', encode(intent))

metadata = get_json('actions/artifacts/' + str(ARTIFACT))
assert metadata['id'] == ARTIFACT and metadata['size_in_bytes'] == SIZE
assert metadata['digest'] == 'sha256:' + DIGEST and not metadata['expired']
assert metadata['workflow_run']['id'] == RUN and metadata['workflow_run']['head_sha'] == PARENT
save(OUT / 'retention_artifact_metadata.json', encode(metadata))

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
save(OUT / 'retention_artifact.zip', archive)
retention_archive = archive
retained_members = safe_inventory(retention_archive)
assert 'original_artifact.zip' in retained_members
assert identity(retained_members['reader.py.txt'])['git_blob'] == 'c2651551c409adbab9146f5d0b0fea92752b32b3'
prior_intent = json.loads(retained_members['recovery_intent.json'])
assert prior_intent['source_commit'] == PARENT
assert prior_intent['original_run_id'] == ORIGINAL_RUN
assert prior_intent['original_artifact_id'] == ORIGINAL_ARTIFACT
archive = retained_members['original_artifact.zip']
assert len(archive) == ORIGINAL_SIZE and hashlib.sha256(archive).hexdigest() == ORIGINAL_DIGEST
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
    missing_payload = {path for path in prepared['physical_payload_paths']
        if 'working_snapshot/ci/final/payload/' + path not in records}
    assert missing_payload == {HIDDEN_WORKFLOW}, sorted(missing_payload)
    hidden = get_json('git/blobs/' + HIDDEN_WORKFLOW_GIT)
    assert hidden['encoding'] == 'base64'
    hidden_body = base64.b64decode(hidden['content'])
    assert identity(hidden_body) == prepared['physical_payload_paths'][HIDDEN_WORKFLOW]
    save(OUT / 'exact_git_workflow.yml.txt', hidden_body)
    for path, expected in prepared['physical_payload_paths'].items():
        actual = (identity(hidden_body) if path == HIDDEN_WORKFLOW else
            records['working_snapshot/ci/final/payload/' + path])
        assert actual == expected, path
    for name, body in selected.items():
        assert retained_members['selected/' + name] == body, name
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
    published[name] = emit_existing(name, selected[name])
result = {'schema': 'p196-whole15-existing-completed-output-recovery-v2',
    'status': 'PASS_READ_ONLY_OUTPUT_RECOVERY_NOT_CANONICAL_ACCEPTANCE',
    'original_run_id': ORIGINAL_RUN, 'original_source_commit': ORIGINAL_COMMIT,
    'original_artifact': {'id': ORIGINAL_ARTIFACT, **identity(archive)},
    'retention_artifact': {'id': ARTIFACT, **identity(retention_archive)},
    'prior_reader_failure_preserved': {'run_id': RUN, 'source_commit': PARENT,
        'missing_zip_member': 'working_snapshot/ci/final/payload/' + HIDDEN_WORKFLOW},
    'recovery_run_id': int(os.environ['GITHUB_RUN_ID']),
    'recovery_source_commit': os.environ['GITHUB_SHA'],
    'reader': identity(Path(__file__).read_bytes()), 'intent': identity(encode(intent)),
    'member_count': len(records), 'members': records, 'recovered_files': published,
    'physical_payload_files_checked': len(prepared['physical_payload_paths']),
    'payload_zip_files_checked': len(prepared['physical_payload_paths']) - 1,
    'exact_git_only_payload': {HIDDEN_WORKFLOW: identity(hidden_body)},
    'hidden_workflow_is_in_original_zip': False,
    'added_payload_files_checked': len(prepared['added_paths']),
    'original_adopter_returncode': adoption['returncode'],
    'original_canonical_preparer_returncode': preparation['returncode'],
    'original_persistence_failure_retained': identity(selected['failure.json']),
    'producer_invocations_this_recovery': 0, 'compiler_invocations': 0,
    'acceptance_validator_invocations': 0, 'original_queries': 0,
    'tree_or_commit_or_ref_mutations': 0, 'git_blob_mutations': 0,
    'local_preparation_disabled': True,
    'qualification': 'Existing exact output bytes are emitted losslessly from the retained recovery archive and original ZIP. The sole missing .github workflow member is checked against its exact previously persisted Git blob and is explicitly outside the original ZIP. Neither producer was invoked. Original HTTP403 and reader KeyError remain historical; independent output and canonical-controls reviews remain required.'}
body = encode(result)
save(OUT / 'recovery_receipt.json', body)
pin = emit_existing('recovery_receipt.json', body)
print('PREPARATION_OUTPUT_RECOVERY_COMPLETE ' + json.dumps({
    'receipt': pin, 'recovered_files': published, 'member_count': len(records),
    'physical_payload_files_checked': result['physical_payload_files_checked']}), flush=True)
