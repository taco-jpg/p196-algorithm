#!/usr/bin/env python3
"""Validate one exact completed canonical artifact. No Lean or original query."""
from pathlib import Path, PurePosixPath
import hashlib, io, json, os, stat, subprocess, sys, time, urllib.error, urllib.parse, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
SOURCE = '5629f6a465b7dd03281eae83217ab9ffeb2d3d05'
BASE = 'd5ee858618573ea980238c14a4651a2cc8ab4bed'
BRANCH = 'research/d64b-closing174-five-residual-artifact-validation'
RUN = 51634341919
JOB = 159601189854
ARTIFACT = 17788352251
ZIP_SHA = '490ebbb9e01feeef0105a1d88addc7da566417668b3e131a2a4d7b0fd94089b1'
ZIP_BYTES = 4218937
CONTROL = Path('research/checkpoints/d64b-closing174-five-residual-gates')
MANIFEST_SHA = '50f8aec7c556ae8b568ba26545f44cef91b943a27f2c498c56c3bd00dcbe5e6b'
VALIDATOR_SHA = '893ba102d5ccfac3239537f88822a962fac17d3a671b13f277c06c3d2e930b13'
OWN_CONTROL = 'research/checkpoints/d64b-closing174-five-residual-artifact-validation/'
OWN_WORKFLOW = '.github/workflows/research-d64b-closing174-five-residual-artifact-validation.yml'
ROOT = Path.cwd()
OUT = Path(os.environ['RUNNER_TEMP']) / 'd64b-closing174-five-residual-artifact-validation'
OUT.mkdir(parents=True, exist_ok=True)
sha = lambda b: hashlib.sha256(b).hexdigest()
binding = lambda p: {'path': str(p), 'sha256': sha(p.read_bytes()), 'bytes': p.stat().st_size}
def git(*args):
    return subprocess.run(['git', *args], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()
assert os.environ['GITHUB_EVENT_NAME'] == 'push'
assert os.environ['GITHUB_REF_NAME'] == BRANCH
assert git('rev-parse', 'HEAD') == os.environ['GITHUB_SHA']
assert git('rev-parse', 'HEAD^') == SOURCE
for path in git('diff', '--name-only', SOURCE, 'HEAD').splitlines():
    assert path == OWN_WORKFLOW or path.startswith(OWN_CONTROL), path
assert sha((CONTROL / 'manifest.json').read_bytes()) == MANIFEST_SHA
validator = ROOT / OWN_CONTROL / 'validate_artifact.py'
assert sha(validator.read_bytes()) == VALIDATOR_SHA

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
assert commit['sha'] == SOURCE and [x['sha'] for x in commit['parents']] == ['d5ee858618573ea980238c14a4651a2cc8ab4bed']
assert run['head_sha'] == SOURCE and run['id'] == RUN and run['run_attempt'] == 1
assert run['status'] == job['status'] == 'completed'
assert run['conclusion'] == job['conclusion'] == 'success'
assert run['event'] == 'push' and run['head_branch'] == 'research/d64b-closing174-five-residual'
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
gate = OUT / 'canonical_gate.json'
log = OUT / 'validator.log'
cmd = [sys.executable, str(validator), '--artifact-dir', str(extracted),
       '--archive', str(archive), '--delivery', str(delivery), '--output', str(gate),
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
          'validator_log': binding(log), 'Lean_launches': 0, 'original_queries': 0,
          'P196_status': 'UNRESOLVED', 'main_branch_mutations': 0}
if gate.is_file():
    record['gate'] = binding(gate)
(OUT / 'validation_execution.json').write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
print(log.read_text(), flush=True)
assert process.returncode == 0
checked = json.loads(gate.read_text())
assert checked['status'] == 'PASS_EXACT_REMOTE_CANONICAL_BUILD_REPLAY_AND_AXIOMS'
assert checked['fresh_official_replays'] == 6 and checked['endpoints_audited'] == 21
assert checked['accepted_unchanged_official_replays'] == 0
print('EXACT_CANONICAL_GATE_BEGIN', flush=True)
print(gate.read_text(), flush=True)
print('EXACT_CANONICAL_GATE_END', flush=True)
print('EXACT_VALIDATION_EXECUTION_BEGIN', flush=True)
print(json.dumps(record, indent=2, sort_keys=True), flush=True)
print('EXACT_VALIDATION_EXECUTION_END', flush=True)
