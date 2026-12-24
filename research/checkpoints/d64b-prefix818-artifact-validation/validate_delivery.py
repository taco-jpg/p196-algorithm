#!/usr/bin/env python3
"""Validate one exact completed canonical artifact. No Lean or original query."""
from pathlib import Path, PurePosixPath
import hashlib, io, json, os, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
SOURCE = '3d371518700d57d38bb72b85242fc3a4f616e8e9'
SOURCE_PARENT = '6c1cd46a2351e83b9a588eec6fe3af1639f502f4'
BRANCH = 'research/d64b-prefix818-artifact-validation'
RUN = 51590289618
JOB = 159453677257
ARTIFACT = 17768949998
ZIP_SHA = '9a3bb3c52f01e6bad16bd9a60bb7c855e0777d65bd2d4d8f96cf4e73b4246184'
ZIP_BYTES = 9305687
CONTROL = Path('research/checkpoints/d64b-prefix818-gates')
MANIFEST_SHA = '6d368e3dd1672a9062c50eb2df24459577c83079a6b96175637e12b979bad6de'
VALIDATOR_SHA = 'b4ee13b426a3bd214ac6a4951d9b4f6eec608430958fa654bdd6d8963e85598a'
OWN_CONTROL = 'research/checkpoints/d64b-prefix818-artifact-validation/'
OWN_WORKFLOW = '.github/workflows/research-d64b-prefix818-artifact-validation.yml'
ROOT = Path.cwd()
OUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-prefix818-artifact-validation'
OUT.mkdir(parents=True, exist_ok=True)
sha = lambda b: hashlib.sha256(b).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p.read_bytes()), 'bytes': p.stat().st_size}
def git(*args):
    return subprocess.run(['git', *args], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()
assert os.environ['GITHUB_EVENT_NAME'] == 'push'
assert os.environ['GITHUB_REF_NAME'] == BRANCH
assert git('rev-parse', 'HEAD') == os.environ['GITHUB_SHA']
assert git('rev-parse', 'HEAD^') == 'a04110af3da566dd77acc48459497f051556c2c8'
assert git('merge-base', SOURCE, 'HEAD') == SOURCE
for path in git('diff', '--name-only', SOURCE, 'HEAD').splitlines():
    assert path == OWN_WORKFLOW or path.startswith(OWN_CONTROL), path
assert sha((CONTROL / 'manifest.json').read_bytes()) == MANIFEST_SHA
validator = CONTROL / 'validate_artifact.py'
assert sha(validator.read_bytes()) == VALIDATOR_SHA
validator = Path(OWN_CONTROL) / 'validate_artifact_with_supplement.py'
assert sha(validator.read_bytes()) == '4f2502b3de066596bbc588634c33257c2b2380de71f3206df3f6638c432762d8'

token = os.environ['GITHUB_TOKEN']
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None
opener = urllib.request.build_opener(NoRedirect)
def request(path):
    url = 'https://api.github.com/repos/' + REPO + path
    headers = {'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
               'User-Agent': 'p196-exact-artifact-validation', 'X-GitHub-Api-Version': '2022-11-28'}
    return opener.open(urllib.request.Request(url, headers=headers), timeout=120)
def api(path):
    with request(path) as response:
        return json.load(response)
run = api('/actions/runs/' + str(RUN))
commit = api('/git/commits/' + SOURCE)
jobs = api('/actions/runs/' + str(RUN) + '/jobs?per_page=100')
artifacts = api('/actions/runs/' + str(RUN) + '/artifacts?per_page=100')
job = next(x for x in jobs['jobs'] if x['id'] == JOB)
artifact = next(x for x in artifacts['artifacts'] if x['id'] == ARTIFACT)
assert commit['sha'] == SOURCE and [x['sha'] for x in commit['parents']] == [SOURCE_PARENT]
assert run['head_sha'] == SOURCE and run['id'] == RUN and run['run_attempt'] == 1
assert run['status'] == job['status'] == 'completed'
assert run['conclusion'] == job['conclusion'] == 'success'
assert run['event'] == 'push' and run['head_branch'] == 'research/d64b-prefix818-gates'
assert job['run_id'] == RUN and job['head_sha'] == SOURCE
assert artifact['digest'] == 'sha256:' + ZIP_SHA and artifact['size_in_bytes'] == ZIP_BYTES
assert artifact['workflow_run']['id'] == RUN and artifact['workflow_run']['head_sha'] == SOURCE
assert not artifact['expired']
delivery = OUT / 'delivery.json'
delivery.write_text(json.dumps({'run': run, 'commit': commit, 'jobs': jobs, 'artifacts': artifacts}, indent=2) + '\n')
try:
    with request('/actions/artifacts/' + str(ARTIFACT) + '/zip') as response:
        raw = response.read(ZIP_BYTES + 1)
except urllib.error.HTTPError as error:
    assert error.code in [301, 302, 303, 307, 308]
    location = error.headers['Location']
    parsed = urllib.parse.urlparse(location)
    assert parsed.scheme == 'https' and parsed.hostname and not parsed.username and not parsed.password
    # Storage receives a new request with no API authorization header.
    with urllib.request.urlopen(urllib.request.Request(location, headers={'User-Agent': 'p196-exact-artifact-validation'}), timeout=120) as response:
        raw = response.read(ZIP_BYTES + 1)
assert len(raw) == ZIP_BYTES and sha(raw) == ZIP_SHA
archive = OUT / 'canonical_artifact.zip'
archive.write_bytes(raw)
extracted = OUT / 'exact_artifact'
extracted.mkdir()
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    names = z.namelist()
    assert len(names) == len(set(names)) and len(names) <= 10000
    assert sum(x.file_size for x in z.infolist()) <= 512 * 1024**2
    for info in z.infolist():
        path = PurePosixPath(info.filename)
        assert not path.is_absolute() and '..' not in path.parts
        assert not stat.S_ISLNK(info.external_attr >> 16)
        target = extracted.joinpath(*path.parts)
        assert target.resolve().is_relative_to(extracted.resolve())
        if info.is_dir():
            target.mkdir(parents=True, exist_ok=True)
        else:
            assert info.file_size <= 64 * 1024**2
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(z.read(info))
supplement_dir = OUT / 'delivery_supplements'
supplement_dir.mkdir()
diagnostic = '.github/workflows/research-d64b-prefix818-failed-module-diagnostics.yml'
supplement_raw = subprocess.run(['git', 'show', SOURCE + ':' + diagnostic], cwd=ROOT,
                               check=True, capture_output=True).stdout
assert sha(supplement_raw) == 'cbf981e977325eb77cdefdd8cfc1b80beb722d053cef2d531b614e90a8ca3b6b'
assert len(supplement_raw) == 2412
(supplement_dir / 'historical_workflow.yml').write_bytes(supplement_raw)
gate = OUT / 'canonical_gate.json'
log = OUT / 'validator.log'
cmd = [sys.executable, str(validator), '--artifact-dir', str(extracted),
       '--archive', str(archive), '--delivery', str(delivery), '--output', str(gate),
       '--supplement-dir', str(supplement_dir),
       '--commit', SOURCE, '--run-id', str(RUN), '--run-attempt', '1',
       '--job-id', str(JOB), '--artifact-id', str(ARTIFACT)]
started = time.monotonic()
with log.open('wb') as out:
    process = subprocess.run(cmd, cwd=ROOT, stdout=out, stderr=subprocess.STDOUT, timeout=300)
record = {'schema': 'p196-exact-artifact-ingestion-execution-v1',
          'status': 'PASS' if process.returncode == 0 else 'FAILED',
          'source_commit': SOURCE, 'validation_commit': os.environ['GITHUB_SHA'],
          'canonical_run_id': RUN, 'canonical_job_id': JOB, 'canonical_artifact_id': ARTIFACT,
          'validation_run_id': os.environ['GITHUB_RUN_ID'], 'validation_run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
          'validator_returncode': process.returncode, 'elapsed_seconds': time.monotonic() - started,
          'archive': binding(archive), 'delivery': binding(delivery), 'validator': binding(validator),
          'supplement': binding(supplement_dir / 'historical_workflow.yml'),
          'prior_ingestion_failed_run': 51594419610, 'original_artifact_unchanged': True,
          'validator_log': binding(log), 'Lean_launches': 0, 'original_queries': 0,
          'P196_status': 'UNRESOLVED', 'main_branch_mutations': 0}
if gate.is_file():
    record['gate'] = binding(gate)
(OUT / 'validation_execution.json').write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
print(log.read_text(), flush=True)
assert process.returncode == 0
checked = json.loads(gate.read_text())
assert checked['status'] == 'PASS_EXACT_REMOTE_CANONICAL_BUILD_REPLAY_AND_AXIOMS'
assert checked['fresh_official_replays'] == 128 and checked['endpoints_audited'] == 11
assert checked['accepted_unchanged_official_replays'] == 0
print('EXACT_CANONICAL_GATE_BEGIN', flush=True)
print(gate.read_text(), flush=True)
print('EXACT_CANONICAL_GATE_END', flush=True)
print('EXACT_VALIDATION_EXECUTION_BEGIN', flush=True)
print(json.dumps(record, indent=2, sort_keys=True), flush=True)
print('EXACT_VALIDATION_EXECUTION_END', flush=True)

for label, name in [('CANONICAL_REPORT', 'verification.json'), ('SOURCE_BOUND_RECEIPT', 'source_bound_receipt.json')]:
    evidence = extracted / name
    print('EXACT_' + label + '_BEGIN', flush=True)
    print(evidence.read_text(), flush=True)
    print('EXACT_' + label + '_END', flush=True)
    print('EXACT_' + label + '_SHA256=' + sha(evidence.read_bytes()), flush=True)
print('EXACT_CANONICAL_GATE_SHA256=' + sha(gate.read_bytes()), flush=True)
