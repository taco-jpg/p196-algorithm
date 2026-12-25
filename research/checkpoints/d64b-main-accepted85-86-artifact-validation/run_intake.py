"""Transport one pinned main-integration artifact and invoke only the reviewed Python intake once."""
from pathlib import Path, PurePosixPath
import hashlib, io, json, os, resource, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request, zipfile

ACTUAL_BINDINGS_READY = True
EXPECTED_FRESH_REPLAYS = 40
EXPECTED_UNCHANGED_REPLAYS = 0
EXPECTED_ARCHIVE_MEMBER_COUNT = 215
EXPECTED_RECEIPT_FILE_COUNT = 214
assert ACTUAL_BINDINGS_READY, 'UNBOUND prospective source; no transport, filesystem mutation or child launch is permitted.'
assert type(EXPECTED_FRESH_REPLAYS) is int and type(EXPECTED_UNCHANGED_REPLAYS) is int
assert EXPECTED_FRESH_REPLAYS == 40 and EXPECTED_FRESH_REPLAYS + EXPECTED_UNCHANGED_REPLAYS == 40
assert type(EXPECTED_ARCHIVE_MEMBER_COUNT) is int and type(EXPECTED_RECEIPT_FILE_COUNT) is int
assert EXPECTED_ARCHIVE_MEMBER_COUNT == EXPECTED_RECEIPT_FILE_COUNT + 1
REPO = 'taco-jpg/p196-algorithm'
BRANCH = 'research/d64b-main-accepted85-86-artifact-validation'
CANONICAL_SOURCE = '69597806ce3fc2e9a756762ed30cbf433ec925f8'
CANONICAL_TREE = '15fc4414a29d1f7acaeaf1d0fe1e742c3fda5a26'
RUN = 51851343608
JOB = 160304687215
ARTIFACT = 17874865820
SIZE = 1011973
DIGEST = '1490ba11848d4b5c69ebbfcec06729e51696a22d200b2ecda57215af06485ee6'
REPORT_SHA256 = 'c4dd956023915dc0765867e49f7a7657a4e6326eeb16f0494386e28cc8b75cf7'
RECEIPT_SHA256 = '864ccdec82e4bdbdabcea1a0c4a51cd5d11ed1bdb0908b5c3c117bbf36643059'
CONTROL = 'research/checkpoints/d64b-accepted85-86-main-20261223'
INTAKE_CONTROL = 'research/checkpoints/d64b-main-accepted85-86-artifact-validation'
SOURCE = Path(__file__).resolve().parent
CHECKOUT = Path(os.environ['GITHUB_WORKSPACE']).resolve()
OUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-main-accepted85-86-intake'
CANONICAL_CHECKOUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-main-accepted85-86-intake-checkout'
CONTRACT_SHA256 = '445d03ac8e3d3019459258712ab728a5ba0233caa6364169e69cc877e0286b9c'
VALIDATOR_SHA256 = '66309b0c9cf2a438595d2dc9600121a95b9c611ee0d952c3410853fe34737bd0'
LAUNCHER_SHA256 = '924bdb1bcaf86ebf7befb50b1753d7b6a6b32b7e3fbd07d0751646d492f373d9'
ACTUAL_PINS_SHA256 = '645f6459c8d394ba523a61d402db31cd32187f2e1d9130d29ce05edc1c603551'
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
        contract['expected_unchanged_replays'], contract['expected_endpoint_audits']) == (133, 93, 40, EXPECTED_FRESH_REPLAYS, EXPECTED_UNCHANGED_REPLAYS, 122)
assert not OUT.exists() and not CANONICAL_CHECKOUT.exists()
OUT.mkdir()
save(OUT / 'transport.py.txt', Path(__file__).read_bytes())
save(OUT / 'input_contract.json', contract_raw)
intent = {'schema': 'p196-main-accepted85-86-first-owner-intake-transport-intent-v1',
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
    'qualification': 'Full immutable checkout used for static source hashes only; full checkout is outside retention. The pinned133-source payload is retained separately.'}))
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
    "integration/README.md",
    "integration/accepted_components.json",
    "integration/ci/collect.py",
    "integration/ci/organization.py",
    "integration/ci/preflight.py",
    "integration/ci/run_canonical.py",
    "integration/ci/verification_inputs.json",
    "kernel-replay-before.json",
    "kernel-replay-ok.json",
    "lake_traces/P196.N228ClosingPrefix85.Core.trace",
    "lake_traces/P196.N228ClosingPrefix85.ExtendedChain.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase55HighBranchExclusions.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase60Bounds.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase60SeventeenBounds.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase61Exclusions.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase61FiveExclusions.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase61Sources.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase61Triples.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase62Exclusions.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase62Preimages.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase62SharpSurvivors.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase62Survivors.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase62ThirdBounds.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase63Source.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase63Triples.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase64EighteenBounds.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase64Exclusion.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase64MiddleRefinement.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase64Preimages.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase64Survivors.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase64TenSources.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase65Sources.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase65ThreeCases.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase67Source.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase71Source.trace",
    "lake_traces/P196.N228ClosingPrefix85.Phase73Tail.trace",
    "lake_traces/P196.N228ClosingPrefix85.SixEdges.trace",
    "lake_traces/P196.N228ClosingPrefix86.Core.trace",
    "lake_traces/P196.N228ClosingPrefix86.EarlierStructure.trace",
    "lake_traces/P196.N228ClosingPrefix86.LowBranchPhase71.trace",
    "lake_traces/P196.N228ClosingPrefix86.MiddleBranchPhase71.trace",
    "lake_traces/P196.N228ClosingPrefix86.Phase72HighTail.trace",
    "lake_traces/P196.N228ClosingPrefix86.Phase72LowThird.trace",
    "lake_traces/P196.N228ClosingPrefix86.Phase72SixCases.trace",
    "lake_traces/P196.N228ClosingPrefix86.Phase73Preimages.trace",
    "lake_traces/P196.N228ClosingPrefix86.Phase73Sharp.trace",
    "lake_traces/P196.N228ClosingPrefix86.Phase74HeadOne.trace",
    "lake_traces/P196.N228ClosingPrefix87.Core.trace",
    "lake_traces/P196.N228ClosingPrefix87.Scalars.trace",
    "organization.log",
    "organization_execution.json",
    "preflight.json",
    "source/lean/P196/N228ClosingPrefix85/Core.lean",
    "source/lean/P196/N228ClosingPrefix85/ExtendedChain.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase55HighBranchExclusions.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase60Bounds.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase60SeventeenBounds.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase61Exclusions.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase61FiveExclusions.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase61Sources.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase61Triples.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase62Exclusions.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase62Preimages.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase62SharpSurvivors.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase62Survivors.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase62ThirdBounds.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase63Source.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase63Triples.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase64EighteenBounds.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase64Exclusion.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase64MiddleRefinement.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase64Preimages.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase64Survivors.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase64TenSources.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase65Sources.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase65ThreeCases.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase67Source.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase71Source.lean",
    "source/lean/P196/N228ClosingPrefix85/Phase73Tail.lean",
    "source/lean/P196/N228ClosingPrefix85/SixEdges.lean",
    "source/lean/P196/N228ClosingPrefix86/Core.lean",
    "source/lean/P196/N228ClosingPrefix86/EarlierStructure.lean",
    "source/lean/P196/N228ClosingPrefix86/LowBranchPhase71.lean",
    "source/lean/P196/N228ClosingPrefix86/MiddleBranchPhase71.lean",
    "source/lean/P196/N228ClosingPrefix86/Phase72HighTail.lean",
    "source/lean/P196/N228ClosingPrefix86/Phase72LowThird.lean",
    "source/lean/P196/N228ClosingPrefix86/Phase72SixCases.lean",
    "source/lean/P196/N228ClosingPrefix86/Phase73Preimages.lean",
    "source/lean/P196/N228ClosingPrefix86/Phase73Sharp.lean",
    "source/lean/P196/N228ClosingPrefix86/Phase74HeadOne.lean",
    "source/lean/P196/N228ClosingPrefix87/Core.lean",
    "source/lean/P196/N228ClosingPrefix87/Scalars.lean",
    "source/lean/registry.d/N228ClosingPrefix85And86Post107.json",
    "source/lean/registry.d/N228ClosingPrefix85Phase55HighBranch.json",
    "source/lean/registry.d/N228ClosingPrefix86.json",
    "source/lean/registry.d/N228ClosingPrefix86EarlierStructure.json",
    "source/lean/registry.d/N228ClosingPrefix86General85Extended.json",
    "source/lean/registry.d/N228ClosingPrefix86Phases7273.json",
    "source/lean/registry.d/N228ClosingPrefix86Sharp85.json",
    "source/lean/registry.d/N228ClosingPrefix87.json",
    "source_bound_receipt.json",
    "verification.json",
    "verification.log",
    "verification_exit_code.txt",
    "workflow/research-d64b-main-accepted85-86.yml"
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
    'schema': 'p196-main-accepted85-86-original-artifact-inventory-v1',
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
        assert len(gate['source_closure']) == 133 and len(gate['selected_modules']) == 40
        assert sum(len(x['requested']) for x in gate['endpoint_audits'].values()) == 122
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
    'schema': 'p196-main-accepted85-86-remote-first-owner-intake-execution-v1',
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
