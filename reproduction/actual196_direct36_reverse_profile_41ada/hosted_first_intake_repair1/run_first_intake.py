#!/usr/bin/env python3
"""Run the first original artifact intake once with the unchanged bound reader."""
import base64, hashlib, json, os, pathlib, subprocess, sys, time, urllib.error, urllib.request
REPO = 'taco-jpg/p196-algorithm'
API = 'https://api.github.com/repos/' + REPO
RUN = 51732831376
ARTIFACT = 17829021977
SOURCE = 'a08225c244dd9fc49b659279eb3f92873193b9e8'
SIZE = 123274436
SHA = '20ac65105917401585d5229b230faa8ce1048d8a6e182535014c929999eb2dc2'
HERE = pathlib.Path(__file__).resolve().parent
WORKFLOW = '.github/workflows/research-41ada-reverse-profile-repair1-first-intake.yml'
BRANCH = 'research/41ada-reverse-profile-repair1-first-intake'
REVIEW_STATUS = 'PASS_REVERSE_REPAIR1_HOSTED_FIRST_INTAKE_SOURCE_REVIEW'

def need(value, message):
    if not value:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def request(path, body=None):
    need(path.startswith('/') and '://' not in path, 'Only the fixed repository API is allowed')
    headers = {'Authorization': 'Bearer ' + os.environ['P196_ARTIFACT_TOKEN'],
               'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28',
               'User-Agent': 'p196-original-artifact-diagnostic'}
    raw = None if body is None else json.dumps(body).encode()
    if raw is not None:
        headers['Content-Type'] = 'application/json'
    with urllib.request.urlopen(urllib.request.Request(API + path, data=raw, headers=headers), timeout=120) as response:
        return json.load(response)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def blob(raw):
    result = request('/git/blobs', {'content': base64.b64encode(raw).decode('ascii'), 'encoding': 'base64'})
    expected = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    need(result.get('sha') == expected, 'Published Git blob differs')
    return expected

def file_pin(path):
    with path.open('rb') as stream:
        return {'bytes': path.stat().st_size,
                'sha256': hashlib.file_digest(stream, 'sha256').hexdigest()}

def immutable(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    return file_pin(path)

def dump(path, value):
    return immutable(path, (json.dumps(value, indent=2) + '\n').encode())

def checked_json(path, expected):
    raw = path.read_bytes()
    need(digest(raw) == expected, 'Pinned metadata changed: ' + str(path))
    return json.loads(raw)

def checkout_head(path):
    result = subprocess.run(['git', '-C', str(path), 'rev-parse', 'HEAD'],
                            check=True, capture_output=True, text=True, timeout=30)
    return result.stdout.strip()

def safe_file(root, relative):
    name = pathlib.PurePosixPath(relative)
    need(not name.is_absolute() and name.parts and
         all(part not in ('', '.', '..') for part in relative.split('/')),
         'Noncanonical pinned path')
    path = root.joinpath(*name.parts)
    need(path.is_file() and not path.is_symlink() and
         path.resolve().is_relative_to(root.resolve()), 'Pinned regular file missing')
    return path

def download_original(path):
    headers = {'Authorization': 'Bearer ' + os.environ['P196_ARTIFACT_TOKEN'],
               'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28'}
    opener = urllib.request.build_opener(NoRedirect())
    try:
        response = opener.open(urllib.request.Request(
            API + '/actions/artifacts/' + str(ARTIFACT) + '/zip', headers=headers), timeout=120)
    except urllib.error.HTTPError as error:
        need(error.code in (301, 302, 303, 307, 308), 'Expected artifact redirect')
        location = error.headers.get('Location', '')
        need(location.startswith('https://'), 'Artifact redirect must use HTTPS')
        response = urllib.request.urlopen(urllib.request.Request(location), timeout=120)
    partial = path.with_suffix(path.suffix + '.partial')
    value, count = hashlib.sha256(), 0
    with response, partial.open('xb') as stream:
        while True:
            block = response.read(min(1024**2, SIZE + 1 - count))
            if not block:
                break
            stream.write(block); value.update(block); count += len(block)
            need(count <= SIZE, 'Original artifact exceeds its exact size')
        stream.flush(); os.fsync(stream.fileno())
    need(count == SIZE and value.hexdigest() == SHA, 'Original artifact bytes differ')
    partial.rename(path)
    return file_pin(path)

def publish_small(path):
    raw = path.read_bytes()
    need(len(raw) <= 4 * 1024**2, 'Metadata publication bound')
    return {'file': path.name, **file_pin(path), 'git_blob': blob(raw)}


def main():
    need(__debug__ and sys.flags.optimize == 0, 'Reader assertions must remain enabled')
    need(os.environ.get('GITHUB_REPOSITORY') == REPO and
         os.environ.get('GITHUB_RUN_ATTEMPT') == '1' and
         os.environ.get('GITHUB_EVENT_NAME') == 'push' and
         os.environ.get('GITHUB_REF') == 'refs/heads/' + BRANCH,
         'Only the sole authorized first-intake workflow attempt is allowed')
    workspace = pathlib.Path(os.environ['GITHUB_WORKSPACE']).resolve()
    out = pathlib.Path(os.environ['RUNNER_TEMP']) / 'p196_reverse_repair1_first_intake'
    need(not out.exists(), 'Fresh first-intake output required; never resume or repeat')
    out.mkdir()
    record = {'schema': 'p196-reverse-profile-repair1-hosted-first-intake-v1',
              'status': 'STARTED_NO_TERMINAL_ACCEPTANCE', 'original_run': RUN,
              'original_source': SOURCE, 'original_artifact': ARTIFACT,
              'original_artifact_bytes': SIZE, 'original_artifact_sha256': SHA,
              'hosted_run': os.environ['GITHUB_RUN_ID'], 'hosted_attempt': 1,
              'hosted_source': os.environ['GITHUB_SHA'], 'reader_invocations': 0,
              'solver_calls': 0, 'Lean_calls': 0, 'native_queries': 0,
              'old_intakes_repeated': 0, 'candidate_exports': 0, 'P196': 'UNRESOLVED'}
    failed = None
    try:
        plan_raw = (HERE / 'plan.json').read_bytes()
        plan = json.loads(plan_raw)
        review = json.loads((HERE / 'independent_review.json').read_bytes())
        need(review.get('status') == REVIEW_STATUS and
             review.get('plan_sha256') == digest(plan_raw) and
             review.get('runner_sha256') == file_pin(pathlib.Path(__file__))['sha256'] and
             review.get('workflow_sha256') == plan['workflow_sha256'],
             'Independent final execution-source review is required')
        need(file_pin(workspace / WORKFLOW)['sha256'] == plan['workflow_sha256'] and
             file_pin(HERE / 'workflow_draft.yml')['sha256'] == plan['workflow_sha256'],
             'Actual and reviewed workflow bytes differ')
        need(plan['original_run'] == RUN and plan['original_artifact'] == ARTIFACT and
             plan['original_source'] == SOURCE and plan['artifact_bytes'] == SIZE and
             plan['artifact_sha256'] == SHA, 'Exact original scope differs')
        native_root = workspace / 'native_source'
        terminal_root = workspace / 'terminal_source'
        need(checkout_head(native_root) == SOURCE and
             checkout_head(terminal_root) == plan['terminal_bundle_commit'] and
             checkout_head(workspace) == os.environ['GITHUB_SHA'], 'Exact checkout commits differ')
        package = native_root / plan['native_package_prefix']
        bundle = terminal_root / plan['terminal_bundle_prefix']
        protected = {}
        for row in plan['terminal_bundle_files']:
            path = safe_file(bundle, row['path'])
            need(file_pin(path) == {'bytes': row['bytes'], 'sha256': row['sha256']},
                 'Unchanged bound reader bundle differs: ' + row['path'])
            protected[str(path)] = file_pin(path)
        need(len(plan['terminal_bundle_files']) == 36, 'Exact 36-file bound bundle')
        need(file_pin(bundle / 'intake_original36_reverse_profile.py')['sha256'] ==
             '7f106d813baa26eb95148b007e4f9d743edb58dddf9b6a859fc494bd7d934723',
             'Exact accepted reader differs')
        checked_json(HERE / 'bound_source_review.json',
                     '76f88286a31d167d4efbe9b11ad0e3ce9d92fb1e7f249be7e59ab069e0b1ceba')
        metadata = checked_json(HERE / 'original_metadata.json', plan['original_metadata_sha256'])
        for rel, pin in plan['native_metadata_files'].items():
            path = safe_file(package, rel); need(file_pin(path)['sha256'] == pin,
                                               'Frozen native metadata differs: ' + rel)
        manifest = checked_json(package / 'manifest.json',
                                '738859fa3e5fe4e9c15b77d6d3ab8f5f7bda97c56ede829b83d29a6cbc507241')
        need(len(manifest['files']) == 263, 'Exact native source/evidence count')
        for row in manifest['files']:
            path = safe_file(package, 'source/' + row['path'])
            need(file_pin(path) == {'bytes': row['bytes'], 'sha256': row['sha256']},
                 'Original native package file differs: ' + row['path'])
        for root in (package, HERE):
            for path in sorted(root.rglob('*')):
                need(not path.is_symlink(), 'No input-tree symlinks')
                if path.is_file():
                    protected[str(path)] = file_pin(path)
        fresh = {'run': request('/actions/runs/' + str(RUN)),
                 'artifact': request('/actions/artifacts/' + str(ARTIFACT))}
        for value in (metadata, fresh):
            run, artifact = value['run'], value['artifact']
            need(run['id'] == RUN and run['head_sha'] == SOURCE and
                 run['head_branch'] == plan['original_branch'] and run['run_attempt'] == 1 and
                 run['status'] == 'completed' and run['conclusion'] == 'success',
                 'Original completed preservation workflow differs')
            need(artifact['id'] == ARTIFACT and artifact['size_in_bytes'] == SIZE and
                 artifact['expired'] is False and artifact['digest'] == 'sha256:' + SHA and
                 artifact['workflow_run']['id'] == RUN and
                 artifact['workflow_run']['head_sha'] == SOURCE, 'Exact original artifact identity')
        dump(out / 'fresh_provider_metadata.json', fresh)
        immutable(out / 'frozen_provider_metadata.json', (HERE / 'original_metadata.json').read_bytes())
        dump(out / 'protected_inputs_before.json', protected)
        download = out / 'original_artifact.zip'
        record['download'] = download_original(download)
        reader_output = out / 'reader_output'
        command = [sys.executable, '-B', str(bundle / 'intake_original36_reverse_profile.py'),
                   '--artifact', str(download), '--artifact-id', str(ARTIFACT),
                   '--artifact-sha256', SHA, '--run-metadata', str(HERE / 'original_metadata.json'),
                   '--source-commit', SOURCE, '--package', str(package)]
        for flag, relative in plan['proof_readbacks']:
            command.extend([flag, str(package / relative)])
        command.extend(['--output', str(reader_output)])
        record['reader_command'] = command
        record['reader_invocations'] = 1
        record['reader_timeout_seconds'] = 1200
        dump(out / 'reader_started.json', record)
        env = os.environ.copy()
        for key in ('P196_ARTIFACT_TOKEN', 'GITHUB_TOKEN', 'GH_TOKEN', 'PYTHONOPTIMIZE', 'PYTHONPATH'):
            env.pop(key, None)
        env['PYTHONDONTWRITEBYTECODE'] = '1'
        start = time.monotonic()
        with (out / 'reader.log').open('xb') as log:
            completed = subprocess.run(command, cwd=bundle, env=env,
                stdout=log, stderr=subprocess.STDOUT, timeout=1200)
            log.flush(); os.fsync(log.fileno())
        record['reader_returncode'] = completed.returncode
        record['reader_seconds'] = time.monotonic() - start
        after = {name: file_pin(pathlib.Path(name)) for name in protected}
        dump(out / 'protected_inputs_after.json', after)
        need(after == protected, 'Frozen reader/package inputs changed')
        need(completed.returncode == 0, 'First original intake did not pass')
        terminal_path = reader_output / 'original_terminal_readback.json'
        terminal = json.loads(terminal_path.read_bytes())
        need(terminal['status'] == 'PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS' and
             terminal['run_id'] == RUN and terminal['source_commit'] == SOURCE and
             terminal['artifact_id'] == ARTIFACT and terminal['artifact_sha256'] == SHA and
             terminal['artifact_bytes'] == SIZE and terminal['original_member_count'] == 289,
             'Actual original terminal readback differs')
        need(terminal['execution'] == {
            'native_queries': 0, 'solver_calls': 0, 'Lean_calls': 0, 'proof_replays': 0,
            'semantic_control_replays': 0, 'candidate_exports': 0,
            'query_emissions': 0, 'original_query_scans': 1}, 'Terminal-only execution boundary')
        record.update(status='PASS_HOSTED_FIRST_ORIGINAL_INTAKE',
                      terminal_readback=file_pin(terminal_path),
                      outcome=terminal['outcome'], classification=terminal['classification'])
    except Exception as error:
        failed = error
        record.update(status='INCOMPLETE_NO_NEW_TERMINAL_ACCEPTANCE',
                      error_type=type(error).__name__, error=str(error))
    finally:
        dump(out / 'hosted_intake_receipt.json', record)
    published = []
    for path in [out / 'hosted_intake_receipt.json',
                 out / 'reader_output/original_terminal_readback.json',
                 out / 'reader_output/original_member_inventory.json',
                 out / 'reader_output/intake_incomplete.json']:
        if path.is_file():
            published.append(publish_small(path))
    dump(out / 'metadata_publication.json', {
        'schema': 'p196-first-intake-metadata-blob-publication-v1', 'files': published,
        'original_archive_retained_for_actions_artifact': str(out / 'original_artifact.zip'),
        'original_archive_sha256': SHA, 'ref_writes': 0, 'proof_calls': 0})
    print(json.dumps({'status': record['status'], 'metadata': published,
                      'output': str(out), 'P196': 'UNRESOLVED'}, sort_keys=True))
    if failed is not None:
        raise failed

if __name__ == '__main__':
    main()
