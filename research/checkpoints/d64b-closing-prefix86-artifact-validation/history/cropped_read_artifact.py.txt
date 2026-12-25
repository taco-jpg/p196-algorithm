"""Inventory one pinned canonical artifact. Never execute its contents or validate proofs."""
from pathlib import Path, PurePosixPath
import hashlib, io, json, os, resource, stat, subprocess, sys, urllib.error, urllib.parse, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
BRANCH = 'research/d64b-literal-cropped-step-artifact-inventory'
CANONICAL_SOURCE = 'bd2cf59276e9f4ea9ce8dadab093347a7a067324'
RUN = 51742344528
JOB = 159955951955
ARTIFACT = 17832345452
SIZE = 4661492
DIGEST = '6df4eda7dfa6b595a073e9e63457c31143e9f5aa10889475559d23f817b32a99'
REPORT_SHA256 = '7a9ef9622b555c9ce1b590fdf5bb6c470565bd3f4fdd8594540e71936d4a6bf2'
RECEIPT_SHA256 = '8c24636fa17786faa31f635382493b1fc7fa7e0079ae2bd397eb599bae2c0151'
OUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-literal-cropped-step-artifact-inventory'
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

def emit(name, body):
    text = body.decode('utf-8')
    parts = [text[i:i + 4096] for i in range(0, len(text), 4096)]
    header = {'name': name, **identity(body), 'encoding': 'utf-8-json-chunks',
              'chunk_count': len(parts)}
    print('D64B_ARTIFACT_FILE_BEGIN ' + json.dumps(header, ensure_ascii=True), flush=True)
    for index, part in enumerate(parts):
        print('D64B_ARTIFACT_FILE_CHUNK ' + json.dumps(
            {'name': name, 'index': index, 'content': part}, ensure_ascii=True), flush=True)
    print('D64B_ARTIFACT_FILE_END ' + json.dumps(header, ensure_ascii=True), flush=True)

assert os.environ['GITHUB_REPOSITORY'] == REPO
assert os.environ['GITHUB_EVENT_NAME'] == 'push'
assert os.environ['GITHUB_REF'] == 'refs/heads/' + BRANCH
assert os.environ['GITHUB_RUN_ATTEMPT'] == '1'
assert hashlib.sha256(Path(__file__).read_bytes()).hexdigest() == sys.argv[1]
actual_parent = subprocess.check_output(['git', 'show', '-s', '--format=%P', 'HEAD']).decode().split()
assert actual_parent == [CANONICAL_SOURCE]
assert not OUT.exists()
OUT.mkdir()
save(OUT / 'reader.py.txt', Path(__file__).read_bytes())
intent = {'status': 'READ_ONLY_CANONICAL_ARTIFACT_INVENTORY_NO_ACCEPTANCE',
    'run_id': int(os.environ['GITHUB_RUN_ID']), 'source_commit': os.environ['GITHUB_SHA'],
    'reader': identity(Path(__file__).read_bytes()), 'original_run': RUN,
    'original_job': JOB, 'original_source_commit': CANONICAL_SOURCE,
    'original_artifact': ARTIFACT, 'expected_archive_bytes': SIZE,
    'expected_archive_sha256': DIGEST, 'maximum_archive_downloads': 1,
    'producer_invocations': 0, 'compiler_invocations': 0,
    'validator_invocations': 0, 'original_queries': 0}
save(OUT / 'intent.json', encode(intent))
emit('diagnostic_intent.json', encode(intent))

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
assert metadata['workflow_run']['head_sha'] == CANONICAL_SOURCE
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
required = {
    'preflight.json',
    'verification.json',
    'source_bound_receipt.json',
    'verification_exit_code.txt',
    'lake_traces/P196.N76LiteralBridge.CroppedStep.trace',
    'kernel-replay-ok.json',
    'source/lean/P196/N76LiteralBridge/CroppedStep.lean',
    'source/lean/registry.d/N76LiteralCroppedStep.json',
    'control/manifest.json',
    'control/source_closure.json',
}
uncompressed_bytes = 0
with zipfile.ZipFile(io.BytesIO(archive)) as z:
    infos = z.infolist()
    assert 1 <= len(infos) <= 4096
    assert len({i.filename for i in infos}) == len(infos)
    assert sum(i.file_size for i in infos) <= 128 * 1024**2
    for item in infos:
        p = PurePosixPath(item.filename)
        assert not p.is_absolute() and p.parts and all(part not in ('..', '.') for part in p.parts)
        assert p.as_posix() == item.filename and '\\' not in item.filename
        assert not item.is_dir()
        assert not stat.S_ISLNK(item.external_attr >> 16) and not (item.flag_bits & 1)
        assert 0 <= item.file_size <= 64 * 1024**2
        body = z.read(item)
        assert len(body) == item.file_size
        records[item.filename] = {
            **identity(body), 'compressed_bytes': item.compress_size, 'crc32': item.CRC,
            'compression_method': item.compress_type, 'external_attr': item.external_attr,
        }
        uncompressed_bytes += len(body)
        if item.filename in required:
            assert len(body) <= 4 * 1024**2
            assert sum(len(b) for b in selected.values()) + len(body) <= 8 * 1024**2
            save(OUT / 'selected' / item.filename, body)
            selected[item.filename] = body
    assert z.testzip() is None
inventory = {
    'schema': 'p196-cropped-step-original-artifact-inventory-v1',
    'status': 'PASS_READ_ONLY_ZIP_INVENTORY_NO_PROOF_ACCEPTANCE',
    'original_source_commit': CANONICAL_SOURCE, 'original_run_id': RUN, 'original_job_id': JOB,
    'original_artifact': {'id': ARTIFACT, **identity(archive)},
    'member_count': len(records), 'uncompressed_bytes': uncompressed_bytes,
    'crc_all_members_passed': True, 'members': records,
    'required_evidence_presence': {name: name in selected for name in sorted(required)},
    'diagnostic_run_id': int(os.environ['GITHUB_RUN_ID']),
    'diagnostic_source_commit': os.environ['GITHUB_SHA'],
    'reader': identity(Path(__file__).read_bytes()),
    'archive_downloads': 1, 'producer_invocations': 0, 'compiler_invocations': 0,
    'validator_invocations': 0, 'original_queries': 0,
    'qualification': 'Safe ZIP transport and exact raw-byte inventory only. No canonical verifier, checker, acceptance validator, imported project code, or mathematical predicate was executed.',
}
inventory_body = encode(inventory)
save(OUT / 'original_artifact_inventory.json', inventory_body)
emit('original_artifact_inventory.json', inventory_body)
emit('original_artifact_metadata.json', metadata_raw)
# Preserve every requested raw file as chunked exact UTF-8 before later pin checks.
# A missing or mismatched file leaves an inspectable inventory, never an acceptance claim.
for name in sorted(selected):
    emit(name, selected[name])
assert required <= set(selected)
assert identity(selected['verification.json'])['sha256'] == REPORT_SHA256
assert identity(selected['source_bound_receipt.json'])['sha256'] == RECEIPT_SHA256
report = json.loads(selected['verification.json'])
receipt = json.loads(selected['source_bound_receipt.json'])
assert report['source_commit'] == CANONICAL_SOURCE
assert receipt['source_commit'] == CANONICAL_SOURCE and int(receipt['run_id']) == RUN
receipted = {}
for row in receipt['files']:
    name = row['path']
    assert name not in receipted and name in records
    assert records[name]['bytes'] == row['bytes']
    assert records[name]['sha256'] == row['sha256']
    receipted[name] = {'bytes': row['bytes'], 'sha256': row['sha256']}
summary = {
    'schema': 'p196-cropped-step-read-only-artifact-transport-result-v1',
    'status': 'PASS_EXACT_PINNED_RAW_EVIDENCE_TRANSPORT_NO_PROOF_ACCEPTANCE',
    'original_source_commit': CANONICAL_SOURCE, 'original_run_id': RUN, 'original_job_id': JOB,
    'original_artifact': {'id': ARTIFACT, **identity(archive)},
    'diagnostic_source_commit': os.environ['GITHUB_SHA'],
    'diagnostic_run_id': int(os.environ['GITHUB_RUN_ID']),
    'reader': identity(Path(__file__).read_bytes()), 'inventory': identity(inventory_body),
    'member_count': len(records), 'uncompressed_bytes': uncompressed_bytes,
    'receipted_file_count': len(receipted), 'receipted_file_identities': receipted,
    'printed_exact_raw_files': {name: identity(body) for name, body in selected.items()},
    'selected_object_metadata_from_original_receipt': receipt['module_objects'],
    'kernel_keys_from_original_report': report['phases']['kernel_replay']['accepted_module_keys'],
    'qualification': 'Object bytes are not inferred from trace or receipt metadata. Printed UTF-8 chunks must be reconstructed, hash-checked and saved as actual Git blobs by the owner before direct-blob access is claimed. The parent retains sole first acceptance-validator ownership.',
    'archive_downloads': 1, 'producer_invocations': 0, 'compiler_invocations': 0,
    'validator_invocations': 0, 'original_queries': 0,
}
summary_body = encode(summary)
save(OUT / 'transport_result.json', summary_body)
emit('transport_result.json', summary_body)
