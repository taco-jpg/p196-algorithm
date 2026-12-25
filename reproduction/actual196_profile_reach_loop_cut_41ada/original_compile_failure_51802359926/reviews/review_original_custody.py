from pathlib import Path
import hashlib
import json

BASE = Path('/workspace/scratch/41adaf5a294f/loop_cut_original_failure_51802359926_0001/preserved')
OUT = Path('/workspace/scratch/41adaf5a294f/loop_cut_root_failure_review')
checks = []

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def read(name):
    return json.loads((BASE / name).read_bytes())

def need(value, name, **details):
    if not value:
        raise AssertionError(name)
    checks.append({'name': name, 'pass': True, **details})

manifest = read('custody_manifest.local.json')
rows = manifest['files']
need(len(rows) == manifest['file_count'] == 25 and len({r['path'] for r in rows}) == 25,
     'complete 25-file custody payload inventory; manifest separately retained')
for row in rows:
    path = BASE / row['path']
    data = path.read_bytes()
    assert not path.is_symlink() and len(data) == row['bytes'] and sha(data) == row['sha256'], row['path']
    if row.get('git_blob'):
        assert git(data) == row['git_blob'], row['path']
need(True, 'all local custody raw SHA256, sizes and supplied Git identities')
run = read('provider/original_run.json')
jobs = read('provider/original_jobs.json')['jobs']
need(run['id'] == 51802359926 and run['run_attempt'] == 1 and
     run['head_sha'] == '5ddab9c9464f83e1612adf068836af41720f0976' and
     run['head_branch'] == 'research/41ada-profile-reach-loop-cut-first-compile' and
     run['path'] == '.github/workflows/research-41ada-profile-reach-loop-cut-first-compile.yml' and
     run['status'] == 'completed' and run['conclusion'] == 'failure' and run['event'] == 'push',
     'original exact source/run/attempt/workflow terminal failure')
need(len(jobs) == 1 and jobs[0]['id'] == 160148281629 and
     jobs[0]['run_id'] == run['id'] and jobs[0]['run_attempt'] == 1 and
     jobs[0]['status'] == 'completed' and jobs[0]['conclusion'] == 'failure',
     'original exact sole job terminal failure')
commit = read('provider/original_activation_commit.json')
need(commit['sha'] == run['head_sha'] and
     [r['sha'] for r in commit['parents']] == ['2d4fccd1b234fe64e5214e5ce3da304dc5854b14'] and
     commit['tree']['sha'] == '48ce7af1c5f07345180d2faf6b3f6031e1329036',
     'actual original activation ancestry')
artifacts = read('provider/original_artifacts.json')['artifacts']
need(len(artifacts) == 1 and artifacts[0]['id'] == 17853989737 and
     artifacts[0]['size_in_bytes'] == 1633669 and
     artifacts[0]['digest'] == 'sha256:b53c7f7e80471357ee73d156a4c560f7a037b4423ffb8ee189dd6820bc24c196',
     'original artifact identity without archive download')
decoder_review = (BASE / 'source/independent_decoder_review.json').read_bytes()
need(sha(decoder_review) == 'ca859c0312bc2403a1007c626353155671eac7a23ebb60489094f44643f2377c' and
     git(decoder_review) == 'bbd46f6abf12e3bff02acc944fb8ce12c44a9622',
     'adopt exact independently accepted decoder review')
need(sha((BASE / 'source/decode_owned_stdout.js').read_bytes()) ==
     'cad5c0769c8b29de093a46916938976739968f2e0be52055b9d00633ab486157',
     'exact reviewed decoder source retained without another invocation')
invocation = read('metadata/original_decode_invocation.json')
need(invocation['original_run_id'] == run['id'] and invocation['original_job_id'] == jobs[0]['id'] and
     invocation['original_attempt'] == 1 and invocation['original_source_commit'] == run['head_sha'] and
     invocation['original_log_fetches'] == invocation['decoder_invocations'] == 1 and
     invocation['files_exported'] == 8 and invocation['planned_roles'] == 23 and invocation['frames'] == 43,
     'one previously reviewed original intake; eight bodies and 23 original roles')
original_log = (BASE / 'provider/original_job.log').read_bytes()
need(len(original_log) == 48965 and sha(original_log) ==
     '0d6f335d01fb3c8b47753ef629fdac73f18ba270b35d6cf54b18fa9314af625c' and
     git(original_log) == '4c47153bbc921bc53d2fe2621377b50abc0f6a35',
     'retained original raw job log identity; no repeat decoding')
role_files = {
    'coordinator_failure': 'coordinator_failure.json',
    'restoration_failure': 'restoration_failure.json',
    'restoration_driver_log': 'restoration_driver_log.log',
    'restoration_started': 'restoration_started.json',
    'runtime_restoration_log': 'runtime_restoration_log.log',
    'runtime_layout_receipt': 'runtime_layout_receipt.json',
    'download_receipt': 'download_receipt.json',
    'native_runtime_ready': 'native_runtime_ready.json',
}
records = {r['role']: r for r in invocation['records']}
need(len(records) == 23 and {r['role'] for r in records.values() if r['status'] == 'EXACT_RAW_BYTES'} == set(role_files),
     'complete exact original role set')
for role, name in role_files.items():
    data = (BASE / 'original_stdout' / name).read_bytes()
    assert len(data) == records[role]['bytes'] and sha(data) == records[role]['sha256'], role
need(True, 'all eight original bodies match accepted intake identities')
failure = read('original_stdout/coordinator_failure.json')
need(failure['phase'] == 'EXACT_INPUT_RESTORATION' and
     failure['compile_helper_invocations'] == failure['official_replays'] ==
     failure['old_import_compiles'] == failure['old_proof_replays'] == 0,
     'actual coordinator records zero compiler/checker/old-proof calls')
restoration = read('original_stdout/restoration_failure.json')
need(restoration['status'] == 'RESTORATION_INCOMPLETE' and
     restoration['error_class'] == 'RemoteDisconnected' and
     restoration['p196_compilations'] == restoration['p196_replays'] == 0,
     'actual restoration exception is RemoteDisconnected before Lean')
need(all(records[role]['status'] == 'ABSENT_FROM_THIS_EXECUTION' for role in
         ['compiler_stage_started', 'compiler_stage_receipt', 'compiler_stage_object',
          'compile_invocation', 'installation_receipt', 'compiled_only_report']),
     'original absence records corroborate explicit zero-call receipts')
root_review = (BASE / 'reference/root_first_compile_review.json').read_bytes()
need(sha(root_review) == '209f6ce0ede8768e40fc44790c5c16746eb2155eae180961a69e1738370d82a5' and
     git(root_review) == '496f6ef3aa695ca8cc4de69b562f365f3af1c56c',
     'exact original Root source approval retained')
need(sha((BASE / 'source/original_restore_inputs.py').read_bytes()) ==
     '483f84457f62acad1ec141b4e06d07b4350468984cbaec1202bebd0234adf9f0' and
     sha((BASE / 'source/original_run_first_compile.py').read_bytes()) ==
     '41b5032daf4e97033af8452c5d7bfda19fa6bd82f295a9ce7b210b09b34caf34',
     'exact original source functions retained for narrow repair')
report = {
    'schema': 'p196-loop-cut-root-original-restoration-failure-review-v1',
    'status': 'PASS_ORIGINAL_PRECOMPILE_RESTORATION_FAILURE_CUSTODY_LOCAL',
    'original_source_commit': run['head_sha'], 'run_id': run['id'], 'job_id': jobs[0]['id'], 'attempt': 1,
    'checks': checks, 'check_count': len(checks), 'phase': 'EXACT_INPUT_RESTORATION',
    'error_class': 'RemoteDisconnected', 'historical_failed_blob': None, 'historical_http_status': None,
    'original_compiler_helper_invocations': 0, 'original_official_replays': 0,
    'new_source_or_object_accepted': False, 'new_mathematics_verified': False,
    'custody_manifest_sha256': sha((BASE / 'custody_manifest.local.json').read_bytes()),
    'independent_decoder_review_sha256': sha(decoder_review),
    'raw_original_bodies': 8, 'raw_original_role_count': 23,
    'original_log_fetches_here': 0, 'decoder_invocations_here': 0,
    'artifact_downloads_here': 0, 'archive_scans_here': 0,
    'compiler_calls_here': 0, 'checker_calls_here': 0,
    'git_publication_pending': True, 'P196': 'UNRESOLVED',
}
path = OUT / 'root_original_failure_review.json'
path.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'checks': len(checks), 'path': str(path), 'sha256': sha(path.read_bytes())}))
