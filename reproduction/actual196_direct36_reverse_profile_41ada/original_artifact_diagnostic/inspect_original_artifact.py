#!/usr/bin/env python3
"""Inspect the original failed construction artifact; never run its contents."""
import base64, hashlib, io, json, os, pathlib, stat, urllib.error, urllib.request, zipfile

REPO = 'taco-jpg/p196-algorithm'
API = 'https://api.github.com/repos/' + REPO
RUN = 51727453757
ARTIFACT = 17825676989
SOURCE = '1f930fdf2f96faadfee972a14b93f3fde46ae2f7'
SIZE = 21439636
SHA = 'c85d66f25f05a2cca9c3b6df758aa10604093fd4f3069308077157a7310d7b22'
WORKER_SHA = 'e6e4dc09504240586de8e5dee2ea1ff4ac31bc671a817fc646c434e85d86f357'
OUT = pathlib.Path('original_artifact_diagnostic')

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

def download_original():
    headers = {'Authorization': 'Bearer ' + os.environ['P196_ARTIFACT_TOKEN'],
               'Accept': 'application/vnd.github+json', 'X-GitHub-Api-Version': '2022-11-28'}
    opener = urllib.request.build_opener(NoRedirect())
    try:
        response = opener.open(urllib.request.Request(API + '/actions/artifacts/' + str(ARTIFACT) + '/zip', headers=headers), timeout=120)
    except urllib.error.HTTPError as error:
        need(error.code in (301, 302, 303, 307, 308), 'Artifact endpoint did not return the expected redirect')
        location = error.headers.get('Location', '')
        need(location.startswith('https://'), 'Artifact redirect must use HTTPS')
        # The temporary object-store request carries no repository authorization header.
        response = urllib.request.urlopen(urllib.request.Request(location), timeout=120)
    with response:
        raw = response.read(SIZE + 1)
    need(len(raw) == SIZE and digest(raw) == SHA, 'Original artifact bytes differ')
    return raw

def save(name, raw):
    path = OUT / name
    with path.open('xb') as handle:
        handle.write(raw)
    return {'path': str(path), 'bytes': len(raw), 'sha256': digest(raw)}

def blob(raw):
    result = request('/git/blobs', {'content': base64.b64encode(raw).decode('ascii'), 'encoding': 'base64'})
    expected = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    need(result.get('sha') == expected, 'Published Git blob differs')
    return expected

def main():
    OUT.mkdir(exist_ok=False)
    metadata = request('/actions/artifacts/' + str(ARTIFACT))
    run = request('/actions/runs/' + str(RUN))
    need(metadata['id'] == ARTIFACT and metadata['size_in_bytes'] == SIZE and not metadata['expired'], 'Artifact metadata scope')
    need(metadata['digest'] == 'sha256:' + SHA and metadata['workflow_run']['id'] == RUN
         and metadata['workflow_run']['head_sha'] == SOURCE, 'Artifact source binding')
    need(run['id'] == RUN and run['head_sha'] == SOURCE and run['run_attempt'] == 1
         and run['status'] == 'completed' and run['conclusion'] == 'success', 'Original workflow scope')
    raw = download_original()
    original = save('P196_Direct36_Reverse_Profile_Original_Run_51727453757.zip', raw)
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        entries = archive.infolist()
        names = [entry.filename for entry in entries]
        need(len(entries) == 283 and len(names) == len(set(names)), 'Original member count or duplicate name')
        for entry in entries:
            path = pathlib.PurePosixPath(entry.filename)
            need(not path.is_absolute() and '..' not in path.parts and '\\' not in entry.filename
                 and not stat.S_ISLNK(entry.external_attr >> 16), 'Unsafe archive member')
        workers = [entry for entry in entries if pathlib.PurePosixPath(entry.filename).name == 'worker.log']
        need(len(workers) == 1 and workers[0].file_size <= 2 * 1024**2, 'One bounded original worker log is required')
        worker = archive.read(workers[0])
        need(digest(worker) == WORKER_SHA, 'Worker log differs from the original job receipt')
        save('worker.log', worker)
        members = [{'name': entry.filename, 'bytes': entry.file_size, 'compressed_bytes': entry.compress_size,
                    'crc32': entry.CRC} for entry in entries]
        selected = []
        basenames = {'status.json', 'summary.json', 'run_status.json', 'bounded_status.json',
                     'native_result.json', 'progress.json', 'checkpoint.json', 'state.json'}
        for entry in entries:
            if '/dfa196_search/runs/' not in entry.filename or pathlib.PurePosixPath(entry.filename).name not in basenames:
                continue
            need(entry.file_size <= 300000, 'Diagnostic JSON exceeds the bounded scope')
            contents = archive.read(entry)
            data = json.loads(contents)
            name = 'diagnostic_' + str(len(selected)) + '_' + pathlib.PurePosixPath(entry.filename).name
            item = save(name, contents)
            item['original_member'] = entry.filename
            selected.append(item)
            print('ORIGINAL_DIAGNOSTIC_JSON ' + entry.filename)
            print(json.dumps(data, sort_keys=True)[:24000])
    inventory = (json.dumps(members, indent=2) + '\n').encode()
    save('members.json', inventory)
    original['git_blob'] = blob(raw)
    worker_blob = blob(worker)
    inventory_blob = blob(inventory)
    report = {'schema': 'p196-original-reverse-profile-worker-diagnostic-v1',
              'status': 'PASS_ORIGINAL_BYTES_AND_WORKER_LOG_DIAGNOSTIC_ONLY',
              'original_run': RUN, 'original_artifact': ARTIFACT, 'original_source': SOURCE,
              'run_attempt': 1, 'original_archive': original,
              'worker_log': {'original_member': workers[0].filename, 'bytes': len(worker),
                             'sha256': WORKER_SHA, 'git_blob': worker_blob},
              'member_count': len(members), 'inventory_git_blob': inventory_blob,
              'selected_original_json': selected,
              'archive_members_executed': 0, 'full_construction_intakes': 0,
              'DIMACS_scans': 0, 'native_queries': 0, 'solver_calls': 0,
              'source_compilations': 0, 'proof_replays': 0,
              'native_outcome': 'UNKNOWN', 'native_worker_exit_code': 1,
              'P196': 'UNRESOLVED'}
    report_raw = (json.dumps(report, indent=2) + '\n').encode()
    save('diagnostic_receipt.json', report_raw)
    report_blob = blob(report_raw)
    print('ORIGINAL_WORKER_LOG_BEGIN')
    print(worker.decode('utf-8')[-32768:])
    print('ORIGINAL_WORKER_LOG_END')
    print(json.dumps({'diagnostic_receipt': report, 'diagnostic_receipt_git_blob': report_blob}, sort_keys=True))

if __name__ == '__main__':
    main()
