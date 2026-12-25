from pathlib import Path
import subprocess, json, hashlib, sys, time, datetime, shutil

ROOT = Path('/workspace/scratch/41adaf5a294f/image_native_terminal_51844881632_0001')
PLAN = ROOT / 'execution_plan.json'
REVIEW = ROOT / 'independent_execution_review.json'
SOURCE_REVIEW = ROOT / 'independent_source_review.json'
READER_ROOT = Path('/tmp/p196_transition_image_terminal_reader_51844881632_0001')
READER = READER_ROOT / 'intake_original36_transition_image.py'
OLD = Path('/tmp/p196_transition_image_preparation_original_51842800549_0001')
OLD_STAGE = OLD / 'input_stage'
OVERLAY = Path('/tmp/p196_transition_image_terminal_staging_51844881632_0001')
PACKAGE = OVERLAY / 'reproduction/actual196_direct36_transition_image_41ada'
OUTPUT = ROOT / 'intake_result'
ATTEMPT = ROOT / 'intake_execution/attempt_0001'
SOURCE = '7d2f58296db48045c3cb6f9f1ebaadc78e0914f6'
SOURCE_REVIEW_SHA = 'c25b821ea8f97a0bf733cd4042082e0eeda14e781fa89bb6facbb73d58d100c1'
READER_SHA = 'c3752bf38be5ee0cd33dd048f7765fd914fdbdad9e43478d35e9a7643faa1fc7'

def sha(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('x', encoding='utf-8') as out:
        out.write(json.dumps(value, sort_keys=True, indent=2) + '\n')

assert __debug__ and sys.flags.optimize == 0
assert not OUTPUT.exists() and not ATTEMPT.exists()
plan_raw = PLAN.read_bytes()
plan = json.loads(plan_raw)
review = json.loads(REVIEW.read_bytes())
assert plan['schema'] == 'p196-transition-image-original-terminal-intake-execution-plan-v1'
assert plan['source_commit'] == SOURCE and plan['run_id'] == 51844881632 and plan['job_id'] == 160283923240 and plan['run_attempt'] == 1
assert plan['reader_sha256'] == READER_SHA and plan['source_review_sha256'] == SOURCE_REVIEW_SHA
assert plan['maximum_reader_invocations'] == plan['maximum_original_query_scans'] == 1
assert plan['automatic_retry'] is False
assert review['status'] == 'PASS_DIRECT36_TRANSITION_IMAGE_TERMINAL_INTAKE_EXECUTION'
assert review['execution_plan_sha256'] == hashlib.sha256(plan_raw).hexdigest()
assert review['invocation_script_sha256'] == sha(Path(__file__))
assert review['reader_sha256'] == READER_SHA and review['source_review_sha256'] == SOURCE_REVIEW_SHA
assert review['source_commit'] == SOURCE and review['run_id'] == 51844881632
assert sha(SOURCE_REVIEW) == SOURCE_REVIEW_SHA and sha(READER) == READER_SHA
assert sha(OLD / 'staging_readback.json') == '7c4ec265a229ad1eb0efad1f343db442d3fcf25169e9edff54ccdecdf83181c6'
assert sha(OVERLAY / 'metadata_overlay_readback.json') == 'ba030ff2a78df0bd9812bdf4f6d1905dd947b06d77b756870c63a6eae287b711'
original_staging = json.loads((OLD / 'staging_readback.json').read_bytes())
overlay = json.loads((OVERLAY / 'metadata_overlay_readback.json').read_bytes())
assert original_staging['status'] == 'PASS_EXACT_ORIGINAL_INTAKE_STAGING' and len(original_staging['files']) == 1137
assert overlay['status'] == 'PASS_METADATA_ONLY_OVERLAY_FROM_EXISTING_STAGING'
assert overlay['source_body_copies'] == 0 and overlay['source_staging_repeated'] is False
protected = {str(OLD_STAGE / row['path']):row['sha256'] for row in original_staging['files']}
for row in original_staging['files']:
    if row['path'].startswith('reproduction/actual196_direct36_transition_image_41ada/'):
        alias = OVERLAY / row['path']
        assert alias.samefile(OLD_STAGE / row['path'])
        protected[str(alias)] = row['sha256']
for row in overlay['metadata_additions']:
    protected[str(OVERLAY / row['path'])] = row['sha256']
for row in plan['reader_source_files']:
    path = READER_ROOT / row['path']
    assert path.resolve().is_relative_to(READER_ROOT.resolve())
    protected[str(path)] = row['sha256']
assert len(plan['reader_source_files']) == 60
protected[str(SOURCE_REVIEW)] = SOURCE_REVIEW_SHA
protected[str(PLAN)] = hashlib.sha256(plan_raw).hexdigest()
protected[str(REVIEW)] = sha(REVIEW)
protected[str(Path(__file__).resolve())] = sha(Path(__file__).resolve())
def snapshot():
    values = {path:sha(Path(path)) for path in protected}
    assert values == protected
    return values
before = snapshot()
archive = ROOT / 'original_archive/P196_Transition_Image_Native_51844881632_Original.zip'
metadata = ROOT / 'original_provider_metadata.json'
artifact = plan['artifact']
assert type(artifact['id']) is int and type(artifact['bytes']) is int and artifact['bytes'] > 0
assert review['artifact_id'] == artifact['id'] and review['artifact_sha256'] == artifact['sha256']
assert archive.is_file() and archive.stat().st_size == artifact['bytes'] and sha(archive) == artifact['sha256']
assert sha(metadata) == plan['provider_metadata_sha256']
assert shutil.disk_usage(ROOT).free >= artifact['bytes'] + 64 * 1024**2
command = [sys.executable, '-E', '-B', str(READER), '--artifact', str(archive),
    '--artifact-id', str(artifact['id']), '--artifact-sha256', artifact['sha256'],
    '--run-metadata', str(metadata), '--source-commit', SOURCE, '--package', str(PACKAGE)]
for flag, name in [
    ('proof-readback','incoming_profile_proof_readback.json'),
    ('anchored-proof-readback','anchored_successor_proof_readback.json'),
    ('reachable-proof-readback','reachable_cutoff_proof_readback.json'),
    ('inactive-proof-readback','inactive_tail_proof_readback.json'),
    ('profile-proof-readback','inactive_profile_proof_readback.json'),
    ('reverse-proof-readback','reverse_profile_proof_readback.json')]:
    command.extend(['--' + flag, str(PACKAGE / name)])
command.extend(['--output', str(OUTPUT)])
assert command == plan['command']
ATTEMPT.mkdir(parents=True, exist_ok=False)
started = {
    'schema':'p196-transition-image-original-terminal-reader-invocation-v1',
    'status':'RUNNING','started_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_commit':SOURCE,'run_id':51844881632,'job_id':160283923240,'run_attempt':1,
    'command':command,'reader_sha256':READER_SHA,'source_review_sha256':SOURCE_REVIEW_SHA,
    'execution_review_sha256':sha(REVIEW),'execution_plan_sha256':sha(PLAN),
    'artifact':artifact,'protected_before':before,'reader_invocations':1,'automatic_retry':False
}
write(ATTEMPT / 'started.json', started)
start = time.monotonic()
code = None
error = None
with (ATTEMPT / 'stdout.log').open('xb') as out, (ATTEMPT / 'stderr.log').open('xb') as err:
    try:
        result = subprocess.run(command, cwd=OVERLAY, stdout=out, stderr=err, timeout=600, check=False)
        code = result.returncode
    except Exception as exc:
        error = {'type':type(exc).__name__,'message':str(exc)}
after = {path:sha(Path(path)) for path in protected}
readback = OUTPUT / 'original_terminal_readback.json'
actual = json.loads(readback.read_bytes()) if readback.is_file() else None
receipt = {
    **started,'status':'PASS' if code == 0 and before == after and actual else 'INCOMPLETE_NO_TERMINAL_ACCEPTANCE',
    'finished_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'exit_code':code,'error':error,'wall_seconds':time.monotonic()-start,
    'protected_after':after,'protected_inputs_unchanged':before == after,
    'archive_sha256_after':sha(archive),'stdout_sha256':sha(ATTEMPT / 'stdout.log'),
    'stderr_sha256':sha(ATTEMPT / 'stderr.log'),
    'actual_terminal_readback_sha256':sha(readback) if readback.is_file() else None,
    'actual_outcome':actual.get('outcome') if actual else None,
    'original_query_scans_reported':actual.get('execution',{}).get('original_query_scans') if actual else None,
    'original_archive_acquisitions':1,'original_log_acquisitions':1,
    'source_staging_repeated':False,'source_body_copies':0,
    'compiler_calls':0,'checker_calls':0,'proof_replays':0,'controls_replayed':0,'native_queries':0,'solver_calls':0
}
write(ATTEMPT / 'receipt.json', receipt)
print(json.dumps({'status':receipt['status'],'exit_code':code,'error':error,
    'wall_seconds':receipt['wall_seconds'],'outcome':receipt['actual_outcome'],
    'protected_inputs_unchanged':before == after,'reader_invocations':1,
    'receipt_sha256':sha(ATTEMPT / 'receipt.json'),
    'stdout':(ATTEMPT / 'stdout.log').read_text(),'stderr':(ATTEMPT / 'stderr.log').read_text()}))
