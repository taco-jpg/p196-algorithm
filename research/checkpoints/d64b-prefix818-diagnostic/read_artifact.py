"""Read one exact failed canonical artifact. No Lean, solver, or repository write."""
from pathlib import Path, PurePosixPath
import hashlib, io, json, os, stat, urllib.error, urllib.parse, urllib.request, zipfile
REPO = 'taco-jpg/p196-algorithm'
COMMIT = 'd145243713997a74564ad1f1c2a27866aab58f8b'
RUN = 51578825036
JOB = 159415484003
ARTIFACT = 17766435267
ZIP_SHA = '565ba56a91fe4d19e66cd41be830ee107b87280ddfc4c604207147304f81fdf1'
ZIP_BYTES = 9172817
MANIFEST_SHA = '813b7149fe5240ed2dedc12e849558f881ff1d7af95d3387a731f343391e124d'
TARGETS = ['P196.N228RootPrefix818.MinimumWidth', 'P196.N228RootPrefix818.Phase15']
out = Path(os.environ['RUNNER_TEMP']) / 'd64b-prefix818-failure-diagnostics'
out.mkdir(parents=True, exist_ok=True)
sha = lambda b: hashlib.sha256(b).hexdigest()
token = os.environ['GITHUB_TOKEN']
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None
opener = urllib.request.build_opener(NoRedirect)
def request(path):
    url = 'https://api.github.com/repos/' + REPO + path
    headers = {'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
               'User-Agent': 'p196-exact-artifact-diagnostics', 'X-GitHub-Api-Version': '2022-11-28'}
    return opener.open(urllib.request.Request(url, headers=headers), timeout=120)
def api(path):
    with request(path) as response:
        return json.load(response)
run = api('/actions/runs/' + str(RUN))
jobs = api('/actions/runs/' + str(RUN) + '/jobs?per_page=100')
artifacts = api('/actions/runs/' + str(RUN) + '/artifacts?per_page=100')
job = next(x for x in jobs['jobs'] if x['id'] == JOB)
artifact = next(x for x in artifacts['artifacts'] if x['id'] == ARTIFACT)
assert run['head_sha'] == COMMIT and run['id'] == RUN and run['run_attempt'] == 1
assert run['status'] == job['status'] == 'completed'
assert run['conclusion'] == job['conclusion'] == 'failure'
assert job['run_id'] == RUN and job['head_sha'] == COMMIT
assert artifact['digest'] == 'sha256:' + ZIP_SHA and artifact['size_in_bytes'] == ZIP_BYTES
assert artifact['workflow_run']['id'] == RUN and artifact['workflow_run']['head_sha'] == COMMIT
assert not artifact['expired']
try:
    with request('/actions/artifacts/' + str(ARTIFACT) + '/zip') as response:
        raw = response.read(ZIP_BYTES + 1)
except urllib.error.HTTPError as error:
    assert error.code in [301, 302, 303, 307, 308]
    location = error.headers['Location']
    parsed = urllib.parse.urlparse(location)
    assert parsed.scheme == 'https' and parsed.hostname and not parsed.username and not parsed.password
    # This new request intentionally contains no API authorization header.
    with urllib.request.urlopen(urllib.request.Request(location, headers={'User-Agent': 'p196-exact-artifact-diagnostics'}), timeout=120) as response:
        raw = response.read(ZIP_BYTES + 1)
assert len(raw) == ZIP_BYTES and sha(raw) == ZIP_SHA
archive = out / 'original_failed_artifact.zip'
archive.write_bytes(raw)
(out / 'delivery.json').write_text(json.dumps({'run': run, 'jobs': jobs, 'artifacts': artifacts}, indent=2) + '\n')
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    names = z.namelist()
    assert len(names) == len(set(names))
    members = {}
    for info in z.infolist():
        p = PurePosixPath(info.filename)
        assert not p.is_absolute() and '..' not in p.parts and not stat.S_ISLNK(info.external_attr >> 16)
        data = z.read(info.filename)
        members[info.filename] = {'sha256': sha(data), 'bytes': len(data)}
    read = lambda name: json.loads(z.read(name))
    m = read('control/manifest.json')
    assert members['control/manifest.json']['sha256'] == MANIFEST_SHA
    receipt = read('source_bound_receipt.json')
    report = read('verification.json')
    assert receipt['source_commit'] == report['source_commit'] == COMMIT
    assert receipt['status'] == 'INCOMPLETE_OR_FAILED'
    assert report['status'] == 'failed' and report['phases']['build']['returncode'] == 1
    assert z.read('verification_exit_code.txt').strip() == b'1'
    target_records = {}
    for module in TARGETS:
        source_member = 'source/' + m['modules'][module]['path']
        source = z.read(source_member)
        assert sha(source) == m['modules'][module]['sha256']
        trace_member = 'lake_traces/' + module + '.trace'
        record = {'source': members[source_member], 'trace_member': trace_member,
                  'trace_present': trace_member in names,
                  'recorded_objects': receipt['module_objects'].get(module, {})}
        if trace_member in names:
            trace = read(trace_member)
            record['trace'] = trace
            (out / (module + '.trace.json')).write_text(json.dumps(trace, indent=2) + '\n')
        target_records[module] = record
    errors = {}
    for name in names:
        if name.startswith('lake_traces/') and name.endswith('.trace'):
            trace = read(name)
            bad = [x for x in trace.get('log', []) if x.get('level') == 'error']
            if bad:
                errors[name] = bad
    result = {'status': 'EXACT_FAILED_ARTIFACT_DIAGNOSTICS_ONLY', 'source_commit': COMMIT,
              'run_id': RUN, 'job_id': JOB, 'artifact_id': ARTIFACT,
              'archive_sha256': ZIP_SHA, 'archive_bytes': ZIP_BYTES,
              'member_count': len(names), 'members': members,
              'canonical_build': report['phases']['build'],
              'canonical_errors': report['errors'], 'targets': target_records,
              'all_trace_errors': errors, 'Lean_launches': 0, 'original_queries': 0,
              'repository_mutations': 0, 'proof_success_claimed': False}
    (out / 'diagnostics.json').write_text(json.dumps(result, indent=2) + '\n')
    for name in ['verification.json', 'source_bound_receipt.json', 'verification.log']:
        (out / name).write_bytes(z.read(name))
print('EXACT_ARTIFACT_DIAGNOSTICS_BEGIN')
print(json.dumps({k: result[k] for k in ['status','source_commit','run_id','artifact_id','archive_sha256','member_count','canonical_build','canonical_errors','targets','all_trace_errors','Lean_launches','original_queries']}, indent=2))
print('EXACT_ARTIFACT_DIAGNOSTICS_END')
