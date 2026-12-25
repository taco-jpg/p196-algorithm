"""Read only the retained failed metadata artifact. Never execute its contents."""
from pathlib import Path, PurePosixPath
import hashlib, io, json, os, resource, stat, subprocess, sys, urllib.error, urllib.parse, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
BRANCH = 'research/d64b-whole17415-preparation-evidence'
FAILED = '9c5084ecc616f3821c9a4fa04ca500cacb27a639'
RUN = 51741242661
ARTIFACT = 17830962213
SIZE = 1732689
DIGEST = '7b872c8d06c690d6d5af441bcc4feee830b08c1aa972fe0cc968c9182005f987'
OUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-whole17415-preparation-evidence'
resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
resource.setrlimit(resource.RLIMIT_CPU, (60, 60))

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

assert os.environ['GITHUB_REPOSITORY'] == REPO
assert os.environ['GITHUB_EVENT_NAME'] == 'push'
assert os.environ['GITHUB_REF'] == 'refs/heads/' + BRANCH
assert os.environ['GITHUB_RUN_ATTEMPT'] == '1'
assert hashlib.sha256(Path(__file__).read_bytes()).hexdigest() == sys.argv[1]
actual_parent = subprocess.check_output(['git', 'show', '-s', '--format=%P', 'HEAD']).decode().split()
assert actual_parent == [FAILED]
assert not OUT.exists()
OUT.mkdir()
save(OUT / 'reader.py.txt', Path(__file__).read_bytes())
save(OUT / 'intent.json', encode({'status': 'READ_EXISTING_FAILURE_ARTIFACT_ONLY',
    'run_id': int(os.environ['GITHUB_RUN_ID']), 'source_commit': os.environ['GITHUB_SHA'],
    'reader': identity(Path(__file__).read_bytes()), 'original_run': RUN,
    'original_artifact': ARTIFACT, 'producer_invocations': 0, 'compiler_invocations': 0,
    'validator_invocations': 0, 'original_queries': 0}))

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

api = 'https://api.github.com/repos/' + REPO + '/actions/artifacts/' + str(ARTIFACT)
headers = {'Authorization': 'Bearer ' + os.environ['GH_TOKEN'],
           'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28'}
with urllib.request.urlopen(urllib.request.Request(api, headers=headers), timeout=60) as response:
    metadata_raw = response.read(1024 * 1024)
metadata = json.loads(metadata_raw)
assert metadata['id'] == ARTIFACT and metadata['size_in_bytes'] == SIZE
assert metadata['digest'] == 'sha256:' + DIGEST and not metadata['expired']
assert metadata['workflow_run']['id'] == RUN
assert metadata['workflow_run']['head_sha'] == FAILED
save(OUT / 'original_artifact_metadata.json', metadata_raw)
try:
    urllib.request.build_opener(NoRedirect).open(
        urllib.request.Request(api + '/zip', headers=headers), timeout=60)
    raise AssertionError('Expected artifact redirect')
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
records = {}
selected = {}
with zipfile.ZipFile(io.BytesIO(archive)) as z:
    infos = z.infolist()
    assert len(infos) == 433 and len({i.filename for i in infos}) == len(infos)
    assert sum(i.file_size for i in infos) <= 32 * 1024**2
    for item in infos:
        p = PurePosixPath(item.filename)
        assert not p.is_absolute() and all(part not in ('..', '.') for part in p.parts)
        assert '\\' not in item.filename and not item.is_dir()
        assert not stat.S_ISLNK(item.external_attr >> 16) and not (item.flag_bits & 1)
        assert item.file_size <= 4 * 1024**2
        body = z.read(item)
        records[item.filename] = identity(body)
        exact = item.filename in ('adoption.log', 'adoption_execution.json', 'failure.json',
                                  'remote_preparation_authority.json')
        saved = item.filename.startswith('working_snapshot/') and p.name in (
            'accepted_whole14_adoption_intent.json', 'accepted_whole14_adoption_receipt.json',
            'accepted_whole14_adoption_failure.json', 'component_acceptance_binding.json')
        if exact or saved:
            assert len(body) <= 1024 * 1024
            save(OUT / 'selected' / item.filename, body)
            selected[item.filename] = {**identity(body), 'content': body.decode('utf-8')}
    assert z.testzip() is None
assert {'adoption.log', 'adoption_execution.json', 'failure.json',
        'remote_preparation_authority.json'} <= set(selected)
assert records['input_manifest.json']['git_blob'] == 'b267efd9f74c772c19fd246f1d84847ada99f038'
assert records['input_manifest.json']['sha256'] == 'ca4418ae7b90904ae332185344d9068dbb0e7707ed7efd287bf567ae595d9b51'
state = {}
for name in ('accepted_whole14_adoption_intent.json', 'accepted_whole14_adoption_receipt.json',
             'accepted_whole14_adoption_failure.json', 'component_acceptance_binding.json'):
    path = 'working_snapshot/' + name
    state[name] = records.get(path)
receipt = {'status': 'PASS_READ_ONLY_EXISTING_FAILURE_EVIDENCE',
    'original_artifact': {'id': ARTIFACT, **identity(archive)},
    'original_run_id': RUN, 'original_source_commit': FAILED,
    'reader': identity(Path(__file__).read_bytes()),
    'diagnostic_run_id': int(os.environ['GITHUB_RUN_ID']),
    'diagnostic_source_commit': os.environ['GITHUB_SHA'],
    'member_count': len(records), 'members': records, 'adopter_output_presence': state,
    'canonical_preparation_log_present': 'canonical_preparation.log' in records,
    'producer_invocations': 0, 'compiler_invocations': 0,
    'validator_invocations': 0, 'original_queries': 0,
    'qualification': 'Independent read-only transport of the retained original ZIP; no producer or acceptance validator execution.'}
save(OUT / 'read_evidence_receipt.json', encode(receipt))
for name, record in selected.items():
    print('EXISTING_FAILURE_TEXT ' + json.dumps({'name': name, **record}, ensure_ascii=False), flush=True)
print('EXISTING_FAILURE_STATE ' + json.dumps({
    'receipt': identity(encode(receipt)), 'adopter_output_presence': state,
    'canonical_preparation_log_present': receipt['canonical_preparation_log_present']}), flush=True)
