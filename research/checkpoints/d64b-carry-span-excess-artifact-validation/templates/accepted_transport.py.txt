"""Transport one pinned SpanFlux artifact and invoke only the reviewed Python intake once."""
from pathlib import Path, PurePosixPath
import hashlib, io, json, os, resource, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request, zipfile

ACTUAL_BINDINGS_READY = True
EXPECTED_FRESH_REPLAYS = 1
EXPECTED_UNCHANGED_REPLAYS = 0
EXPECTED_ARCHIVE_MEMBER_COUNT = 231
EXPECTED_RECEIPT_FILE_COUNT = 230
assert ACTUAL_BINDINGS_READY, 'UNBOUND prospective source; no transport, filesystem mutation or child launch is permitted.'
assert type(EXPECTED_FRESH_REPLAYS) is int and type(EXPECTED_UNCHANGED_REPLAYS) is int
assert EXPECTED_FRESH_REPLAYS == 1 and EXPECTED_FRESH_REPLAYS + EXPECTED_UNCHANGED_REPLAYS == 1
assert type(EXPECTED_ARCHIVE_MEMBER_COUNT) is int and type(EXPECTED_RECEIPT_FILE_COUNT) is int
assert EXPECTED_ARCHIVE_MEMBER_COUNT == EXPECTED_RECEIPT_FILE_COUNT + 1
REPO = 'taco-jpg/p196-algorithm'
BRANCH = 'research/d64b-carry-span-flux-artifact-validation'
CANONICAL_SOURCE = '68c3a2816cd1e2efb88a5c8d21e6bc46a705bc4f'
CANONICAL_TREE = 'c54594fbb2a0a7508aa8e97f1921dfc9d248146d'
RUN = 51883473792
JOB = 160408073837
ARTIFACT = 17887275340
SIZE = 3394343
DIGEST = 'bf71eb01c49c3a112c26a381c8e4bae552f7090e14523e775d4ec4db9a6c7ad2'
REPORT_SHA256 = 'b343db06eeadc78d2b513238c53ce58406d31b0e84caae27d098ecf32716026d'
RECEIPT_SHA256 = '94592e9d0320f34c78b086f73c1f3cfe6a3e916beb2de1dd3595d92dfd3a73aa'
CONTROL = 'research/checkpoints/d64b-carry-span-flux'
INTAKE_CONTROL = 'research/checkpoints/d64b-carry-span-flux-artifact-validation'
SOURCE = Path(__file__).resolve().parent
CHECKOUT = Path(os.environ['GITHUB_WORKSPACE']).resolve()
OUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-carry-span-flux-intake'
CANONICAL_CHECKOUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-carry-span-flux-intake-checkout'
CONTRACT_SHA256 = '8221b394145424e69ad768e4df15964b7d594d19baa2458a1efa1b8e94682bd9'
VALIDATOR_SHA256 = '2b60bc7163ca1a9a873d3b02634c060587054d7c95e8167ef70eff713ac8fc08'
LAUNCHER_SHA256 = 'd5586f96a0320503e059dc822aa63a558c9a333b4557df3089b64bcccd5f17e0'
ACTUAL_PINS_SHA256 = 'e319d780bbe46db7f738f10cbe794eb9b8c2711b3cdda51c31e20fe31e2524c6'
resource.setrlimit(resource.RLIMIT_AS, (1024 * 1024**2, 1024 * 1024**2))
resource.setrlimit(resource.RLIMIT_CPU, (60, 300))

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
        contract['expected_unchanged_replays'], contract['expected_endpoint_audits']) == (91, 90, 1, EXPECTED_FRESH_REPLAYS, EXPECTED_UNCHANGED_REPLAYS, 4)
assert not OUT.exists() and not CANONICAL_CHECKOUT.exists()
OUT.mkdir()
save(OUT / 'transport.py.txt', Path(__file__).read_bytes())
save(OUT / 'input_contract.json', contract_raw)
intent = {'schema': 'p196-span-flux-first-owner-intake-transport-intent-v1',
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

# Materialize the immutable Git tree without importing or running project code.
checkout_command = ['git', 'worktree', 'add', '--detach', str(CANONICAL_CHECKOUT), CANONICAL_SOURCE]
checkout_result = subprocess.run(checkout_command, cwd=CHECKOUT, stdout=subprocess.PIPE,
    stderr=subprocess.STDOUT, timeout=60)
save(OUT / 'canonical_checkout_git.log', checkout_result.stdout)
assert checkout_result.returncode == 0
assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=CANONICAL_CHECKOUT).decode().strip() == CANONICAL_SOURCE
assert subprocess.check_output(['git', 'rev-parse', 'HEAD^{tree}'], cwd=CANONICAL_CHECKOUT).decode().strip() == CANONICAL_TREE
save(OUT / 'canonical_checkout.json', encode({
    'source_commit': CANONICAL_SOURCE, 'source_tree': CANONICAL_TREE,
    'path': str(CANONICAL_CHECKOUT), 'command': checkout_command,
    'returncode': checkout_result.returncode, 'compiler_invocations': 0,
    'qualification': 'Full immutable checkout used for static source hashes only; full checkout is outside retention. The pinned91-source payload is retained separately.'}))
copied = {}
for name, expected in contract['payload_files'].items():
    relative = safe_relative(name)
    source = CHECKOUT / relative
    assert not source.is_symlink() and source.is_file()
    body = source.read_bytes()
    assert identity(body) == expected, name
    save(OUT / 'payload' / relative, body)
    copied[name] = expected
# Every tool/config file is in payload_files with full SHA256/Git/length identity.
for filename, expected in contract['runtime_input_files'].items():
    relative = safe_relative(filename)
    source = SOURCE / relative
    assert source.is_file() and not source.is_symlink()
    raw = source.read_bytes()
    assert identity(raw) == expected, filename
    save(OUT / relative, raw)
assert identity((OUT / 'validate_artifact.py').read_bytes())['sha256'] == VALIDATOR_SHA256
assert identity((OUT / 'run_validator_once.py').read_bytes())['sha256'] == LAUNCHER_SHA256
assert identity((OUT / 'actual_pins.json').read_bytes())['sha256'] == ACTUAL_PINS_SHA256
source_peer = json.loads((OUT / 'independent_source_controls_review.json').read_bytes())
assert source_peer['status'] == 'PASS' and source_peer['final_remote_context_approved'] is False
assert source_peer['source_commit'] == CANONICAL_SOURCE
assert source_peer['validator_sha256'] == VALIDATOR_SHA256
assert source_peer['launcher_sha256'] == LAUNCHER_SHA256
assert source_peer['actual_pins_sha256'] == ACTUAL_PINS_SHA256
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
    "canonical_execution.json",
    "canonical_intent.json",
    "catalog.patch",
    "generated_catalog_outputs.json",
    "integration/README.md",
    "integration/ci/collect.py",
    "integration/ci/organization.py",
    "integration/ci/preflight.py",
    "integration/ci/run_canonical.py",
    "integration/ci/verification_inputs.json",
    "integration/dependency_authority.json",
    "integration/source_closure.json",
    "kernel-replay-before.json",
    "kernel-replay-ok.json",
    "lake_traces/P196.N228CarryHistory.SpanFlux.trace",
    "organization.log",
    "organization_execution.json",
    "preflight.json",
    "source/lean/P196/N228CarryHistory/SpanFlux.lean",
    "source/lean/registry.d/N228CarryHistorySpanFlux.json",
    "source_bound_receipt.json",
    "verification.json",
    "verification.log",
    "verification_exit_code.txt",
    "workflow/research-d64b-carry-span-flux.yml",
}
uncompressed_bytes = 0
with zipfile.ZipFile(io.BytesIO(archive)) as z:
    infos = z.infolist()
    assert 1 <= len(infos) <= 2000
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
assert uncompressed_bytes == contract['expected_archive_uncompressed_bytes']
inventory = {
    'schema': 'p196-span-flux-original-artifact-inventory-v1',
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
        assert gate['status'] == 'PASS_CHANGED_ONLY_CANONICAL_ARTIFACT'
        assert gate['source_commit'] == CANONICAL_SOURCE and gate['source_tree'] == CANONICAL_TREE
        assert gate['fresh_replays'] == EXPECTED_FRESH_REPLAYS and gate['accepted_unchanged'] == EXPECTED_UNCHANGED_REPLAYS
        assert len(gate['source_closure']) == 91 and len(gate['selected_modules']) == 1
        assert sum(len(x['requested']) for x in gate['endpoint_audits'].values()) == 4
        assert sorted(gate['selected_modules']) == contract['expected_selected_modules_sorted']
        assert gate['fresh_selected_modules'] == contract['expected_selected_modules_sorted']
        assert gate['accepted_unchanged_selected_modules'] == []
        assert gate['source_bound_receipt_sha256'] == RECEIPT_SHA256
        assert gate['canonical_report_sha256'] == REPORT_SHA256
        assert gate['prior_replay_ledger_sha256'] == contract['expected_pre_replay_ledger_sha256']
        assert gate['canonical_intent_sha256'] == contract['expected_canonical_intent_sha256']
        assert gate['compiler_invocations'] == gate['original_queries'] == 0
        assert gate['main_publication_claimed'] is False
    except BaseException as error:
        failure = 'POST_LAUNCHER_OUTPUT_BINDING: ' + repr(error)
result = {
    'schema': 'p196-span-flux-remote-first-owner-intake-execution-v1',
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
    'canonical_checkout': identity((OUT / 'canonical_checkout.json').read_bytes()),
    'source_review': identity((OUT / 'independent_source_controls_review.json').read_bytes()),
    'archive_extractions': 1, 'full_checkout_retained': False,
    'archive_downloads': 1, 'compiler_invocations': 0, 'original_queries': 0,
    'no_replay_or_compilation': True,
    'qualification': 'Remote Python artifact validation only. The original canonical build, official replay and audits are not rerun. Object bytes are not inferred from receipt metadata. Final independent actual-output review remains required.'}
save(OUT / 'transport_execution.json', encode(result))
emit('transport_execution.json', encode(result))
assert returncode == 0 and failure is None, failure
