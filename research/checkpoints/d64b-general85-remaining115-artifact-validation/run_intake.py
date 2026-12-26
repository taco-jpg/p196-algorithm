"""Transport one pinned Remaining115Direct9Repair02 artifact and invoke only the reviewed Python intake once."""
from pathlib import Path, PurePosixPath
import hashlib, io, json, os, resource, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request, zipfile

ACTUAL_BINDINGS_READY = True
EXPECTED_FRESH_REPLAYS = 2
EXPECTED_UNCHANGED_REPLAYS = 0
EXPECTED_ARCHIVE_MEMBER_COUNT = 111
EXPECTED_RECEIPT_FILE_COUNT = 95
assert ACTUAL_BINDINGS_READY, 'UNBOUND prospective source; no transport, filesystem mutation or child launch is permitted.'
assert type(EXPECTED_FRESH_REPLAYS) is int and type(EXPECTED_UNCHANGED_REPLAYS) is int
assert EXPECTED_FRESH_REPLAYS >= 1 and EXPECTED_FRESH_REPLAYS + EXPECTED_UNCHANGED_REPLAYS == 2
assert type(EXPECTED_ARCHIVE_MEMBER_COUNT) is int and type(EXPECTED_RECEIPT_FILE_COUNT) is int
assert EXPECTED_ARCHIVE_MEMBER_COUNT == EXPECTED_RECEIPT_FILE_COUNT + 16
REPO = 'taco-jpg/p196-algorithm'
BRANCH = 'research/d64b-general85-remaining115-artifact-validation'
CANONICAL_SOURCE = '00be328e64779b3455750563149a6a5f610a1fac'
CANONICAL_TREE = 'd09a45df6fcf0491d5d108f2000f778046b59328'
RUN = 51965149187
JOB = 160667075472
ARTIFACT = 17918906634
SIZE = 9705734
DIGEST = '89bd1ef68e10608c119a6ccb92e525b63aa0465ffe764c60f9e811d63bc9e7b7'
REPORT_SHA256 = '367c1e5f90c9c7a8e7adc7baaec161ee54ac261d033aaacf038fc7a7508bcfcc'
RECEIPT_SHA256 = '512867e68177fcd85f8272483f5aa9a02384dc9586152e776e561f5a92e504e9'
CONTROL = 'research/checkpoints/d64b-general85-remaining115'
INTAKE_CONTROL = 'research/checkpoints/d64b-general85-remaining115-artifact-validation'
SOURCE = Path(__file__).resolve().parent
CHECKOUT = Path(os.environ['GITHUB_WORKSPACE']).resolve()
OUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-general85-remaining115-intake'
CONTRACT_SHA256 = '401a4c0f539a1f52cfd401be159efc0de871b1b522168cb460d395dc7feac1d3'
VALIDATOR_SHA256 = '67ed876543b0339a05486d1393b569bd7dc03dba905b4e577faa4e7b84a9b604'
LAUNCHER_SHA256 = '787399b812a7851215bc30679a9738b97362f4b476ed6981fb2ba3af70b72d3f'
DELIVERY_SHA256 = '179e6c9cd815e67a97f2b70390f7083c960b2d766e86fd4aa7e1f2d9ce00b2f1'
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

def safe_relative(name):
    p = PurePosixPath(name)
    assert not p.is_absolute() and p.parts and all(x not in ('.', '..') for x in p.parts)
    assert p.as_posix() == name and '\\' not in name
    return Path(*p.parts)

assert os.environ['GITHUB_REPOSITORY'] == REPO
assert os.environ['GITHUB_EVENT_NAME'] == 'push'
assert os.environ['GITHUB_REF'] == 'refs/heads/' + BRANCH
assert os.environ['GITHUB_RUN_ATTEMPT'] == '1'
assert hashlib.sha256(Path(__file__).read_bytes()).hexdigest() == sys.argv[1]
assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=CHECKOUT).decode().strip() == os.environ['GITHUB_SHA']
actual_parent = subprocess.check_output(['git', 'show', '-s', '--format=%P', 'HEAD'], cwd=CHECKOUT).decode().split()
assert actual_parent == [CANONICAL_SOURCE]
assert subprocess.check_output(['git', 'rev-parse', CANONICAL_SOURCE + '^{tree}'], cwd=CHECKOUT).decode().strip() == CANONICAL_TREE
contract_raw = (SOURCE / 'input_contract.json').read_bytes()
assert identity(contract_raw)['sha256'] == CONTRACT_SHA256
contract = json.loads(contract_raw)
assert contract['canonical_source'] == CANONICAL_SOURCE and contract['canonical_tree'] == CANONICAL_TREE
assert contract['canonical_run'] == RUN and contract['canonical_job'] == JOB and contract['canonical_artifact'] == ARTIFACT
assert contract['archive_bytes'] == SIZE and contract['archive_sha256'] == DIGEST
assert (contract['expected_closure_modules'], contract['expected_baseline_modules'],
        contract['expected_selected_modules'], contract['expected_fresh_replays'],
        contract['expected_unchanged_replays'], contract['expected_endpoint_audits']) == (115, 113, 2, EXPECTED_FRESH_REPLAYS, EXPECTED_UNCHANGED_REPLAYS, 6)
assert not OUT.exists()
OUT.mkdir()
save(OUT / 'transport.py.txt', Path(__file__).read_bytes())
save(OUT / 'input_contract.json', contract_raw)
intent = {'schema': 'p196-general85-remaining115-first-owner-intake-transport-intent-v1',
    'status': 'STARTED_TRANSPORT_VALIDATOR_NOT_STARTED',
    'validation_run_id': int(os.environ['GITHUB_RUN_ID']),
    'validation_commit': os.environ['GITHUB_SHA'],
    'source_commit': CANONICAL_SOURCE, 'canonical_run_id': RUN,
    'canonical_job_id': JOB, 'canonical_artifact_id': ARTIFACT,
    'transport': identity(Path(__file__).read_bytes()), 'contract': identity(contract_raw),
    'expected_archive_bytes': SIZE, 'expected_archive_sha256': DIGEST,
    'maximum_archive_downloads': 1, 'maximum_owner_launcher_invocations': 1,
    'owner_validator_invocations_at_intent': 0,
    'compiler_invocations': 0, 'original_queries': 0,
    'no_retry_on_failure_or_unknown_result': True}
save(OUT / 'transport_intent.json', encode(intent))
emit('transport_intent.json', encode(intent))

copied = {}
for name, expected in contract['payload_files'].items():
    relative = safe_relative(name)
    source = CHECKOUT / relative
    assert not source.is_symlink() and source.is_file()
    body = source.read_bytes()
    assert identity(body) == expected, name
    save(OUT / 'payload' / relative, body)
    copied[name] = expected
for prefix, pins in [('tools', contract['unchanged_tools_git_blobs']),
                     ('lean', contract['unchanged_lean_inputs_git_blobs'])]:
    for name, expected in pins.items():
        relative = safe_relative(prefix + '/' + name)
        source = CHECKOUT / relative
        assert not source.is_symlink() and source.is_file()
        body = source.read_bytes()
        assert identity(body)['git_blob'] == expected, str(relative)
        assert relative.as_posix() not in copied
        save(OUT / 'payload' / relative, body)
        copied[relative.as_posix()] = identity(body)
for filename, target, expected in [
    ('validate_artifact.py', OUT / 'payload' / INTAKE_CONTROL / 'validate_artifact.py', VALIDATOR_SHA256),
    ('run_validator_once.py', OUT / 'run_validator_once.py', LAUNCHER_SHA256),
    ('delivery.json', OUT / 'delivery.json', DELIVERY_SHA256)]:
    body = (SOURCE / filename).read_bytes()
    assert identity(body)['sha256'] == expected, filename
    save(target, body)
save(OUT / 'payload_copy_identity.json', encode(copied))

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
    "preflight.json",
    "verification.json",
    "source_bound_receipt.json",
    "verification_exit_code.txt",
    "kernel-replay-ok.json",
    "kernel-replay-before.json",
    "control/manifest.json",
    "control/source_closure.json",
    "source/lean/registry.d/N228ClosingPrefix85Phase46FifteenThirteenSources.json",
    "source/lean/registry.d/N228ClosingPrefix85Phase50NoFifteenEighteen.json",
    "lake_traces/P196.N228ClosingPrefix85.Phase46FifteenThirteenSources.trace",
    "source/lean/P196/N228ClosingPrefix85/Phase46FifteenThirteenSources.lean",
    "lake_traces/P196.N228ClosingPrefix85.Phase50NoFifteenEighteen.trace",
    "source/lean/P196/N228ClosingPrefix85/Phase50NoFifteenEighteen.lean",
}
uncompressed_bytes = 0
with zipfile.ZipFile(io.BytesIO(archive)) as z:
    infos = z.infolist()
    assert 1 <= len(infos) <= 4096
    assert len({item.filename for item in infos}) == len(infos)
    assert sum(item.file_size for item in infos) <= 128 * 1024**2
    for item in infos:
        relative = safe_relative(item.filename)
        assert not item.is_dir() and not stat.S_ISLNK(item.external_attr >> 16)
        assert not (item.flag_bits & 1) and 0 <= item.file_size <= 64 * 1024**2
        body = z.read(item)
        assert len(body) == item.file_size
        records[item.filename] = {
            **identity(body), 'compressed_bytes': item.compress_size, 'crc32': item.CRC,
            'compression_method': item.compress_type, 'external_attr': item.external_attr}
        uncompressed_bytes += len(body)
        save(OUT / 'exact_artifact' / relative, body)
        if item.filename in required:
            assert len(body) <= 4 * 1024**2
            assert sum(len(b) for b in selected.values()) + len(body) <= 8 * 1024**2
            selected[item.filename] = body
    assert z.testzip() is None
assert len(records) == contract['expected_archive_member_count'] == EXPECTED_ARCHIVE_MEMBER_COUNT
assert set(records) == set(contract['expected_archive_members'])
inventory = {
    'schema': 'p196-general85-remaining115-original-artifact-inventory-v1',
    'status': 'PASS_EXACT_TRANSPORT_OWNER_VALIDATOR_NOT_STARTED',
    'source_commit': CANONICAL_SOURCE, 'canonical_run_id': RUN, 'canonical_job_id': JOB,
    'artifact': {'id': ARTIFACT, **identity(archive)},
    'member_count': len(records), 'uncompressed_bytes': uncompressed_bytes,
    'crc_all_members_passed': True, 'members': records,
    'required_evidence_presence': {name: name in selected for name in sorted(required)},
    'archive_downloads': 1, 'owner_validator_invocations': 0,
    'compiler_invocations': 0, 'original_queries': 0}
inventory_body = encode(inventory)
save(OUT / 'original_artifact_inventory.json', inventory_body)
emit('original_artifact_inventory.json', inventory_body)
emit('original_artifact_metadata.json', metadata_raw)
for name in sorted(selected):
    emit(name, selected[name])
assert required <= set(selected)
assert identity(selected['verification.json'])['sha256'] == REPORT_SHA256
assert identity(selected['source_bound_receipt.json'])['sha256'] == RECEIPT_SHA256
report = json.loads(selected['verification.json'])
receipt = json.loads(selected['source_bound_receipt.json'])
assert report['source_commit'] == receipt['source_commit'] == CANONICAL_SOURCE
assert int(receipt['run_id']) == RUN
receipted = {}
for row in receipt['files']:
    name = row['path']
    assert name not in receipted and name in records
    assert records[name]['bytes'] == row['bytes'] and records[name]['sha256'] == row['sha256']
    receipted[name] = {'bytes': row['bytes'], 'sha256': row['sha256']}
assert len(receipted) == contract['expected_receipt_file_count'] == EXPECTED_RECEIPT_FILE_COUNT

launcher_path = OUT / 'run_validator_once.py'
assert identity(launcher_path.read_bytes())['sha256'] == LAUNCHER_SHA256
launcher_log = OUT / 'owner_launcher.log'
started = time.monotonic()
returncode = None
failure = None
try:
    with launcher_log.open('xb') as stream:
        process = subprocess.run([sys.executable, str(launcher_path)], cwd=OUT,
            stdout=stream, stderr=subprocess.STDOUT, timeout=330)
    returncode = process.returncode
except BaseException as error:
    failure = repr(error)
outputs = {}
for name in ['local_validation_intent.json', 'local_validation.log',
             'validation_execution.json', 'validated_gate.json', 'owner_launcher.log']:
    path = OUT / name
    if path.is_file():
        body = path.read_bytes()
        outputs[name] = identity(body)
        emit(name, body)
if returncode == 0 and failure is None:
    try:
        validation = json.loads((OUT / 'validation_execution.json').read_bytes())
        gate = json.loads((OUT / 'validated_gate.json').read_bytes())
        assert validation['status'] == 'PASS' and validation['validator_returncode'] == 0
        assert validation['validator_runs'] == 1 and validation['source_commit'] == CANONICAL_SOURCE
        assert gate['status'] == 'PASS_EXACT_REMOTE_CANONICAL_BUILD_REPLAY_AND_AXIOMS'
        assert gate['source_commit'] == CANONICAL_SOURCE
        assert gate['fresh_official_replays'] == EXPECTED_FRESH_REPLAYS and gate['accepted_unchanged_official_replays'] == EXPECTED_UNCHANGED_REPLAYS
        assert gate['endpoints_audited'] == 6 and gate['closure_source_byte_bindings_checked'] == 115
        assert gate['required_fresh_modules'] == contract['required_fresh_modules']
        assert gate['required_new_module_prior_keys_differ'] is True
        assert set(contract['required_fresh_modules']) <= set(gate['fresh_selected_modules'])
        assert len(gate['fresh_selected_modules']) == contract['expected_fresh_replays']
        assert len(gate['accepted_unchanged_selected_modules']) == contract['expected_unchanged_replays']
        assert sorted(gate['fresh_selected_modules'] + gate['accepted_unchanged_selected_modules']) == contract['expected_selected_modules_sorted']
        assert gate['prior_and_current_replay_partition_verified'] is True
    except BaseException as error:
        failure = 'POST_LAUNCHER_OUTPUT_BINDING: ' + repr(error)
result = {
    'schema': 'p196-general85-remaining115-remote-first-owner-intake-execution-v1',
    'status': 'PASS' if returncode == 0 and failure is None else 'FAILED_OR_INTERRUPTED',
    'source_commit': CANONICAL_SOURCE, 'canonical_run_id': RUN, 'canonical_job_id': JOB,
    'canonical_artifact_id': ARTIFACT, 'validation_commit': os.environ['GITHUB_SHA'],
    'validation_run_id': int(os.environ['GITHUB_RUN_ID']),
    'validation_run_attempt': int(os.environ['GITHUB_RUN_ATTEMPT']),
    'transport': identity(Path(__file__).read_bytes()), 'contract': identity(contract_raw),
    'launcher': identity(launcher_path.read_bytes()), 'launcher_returncode': returncode,
    'launcher_invocations': 1, 'elapsed_seconds': time.monotonic() - started,
    'failure': failure, 'archive': identity(archive), 'inventory': identity(inventory_body),
    'member_count': len(records), 'uncompressed_bytes': uncompressed_bytes,
    'receipted_file_count': len(receipted), 'receipt_file_identities': receipted,
    'payload_files_copied': len(copied), 'outputs': outputs,
    'archive_downloads': 1, 'compiler_invocations': 0, 'original_queries': 0,
    'no_replay_or_compilation': True,
    'qualification': 'Remote Python artifact validation only. The original canonical build, official replay and audits are not rerun. Object bytes are not inferred from receipt metadata. Final independent actual-output review remains required.'}
save(OUT / 'transport_execution.json', encode(result))
emit('transport_execution.json', encode(result))
assert returncode == 0 and failure is None, failure
