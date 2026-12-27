#!/usr/bin/env python3
"""Recover five original object bytes from one authenticated archive; no proof execution."""
from pathlib import Path, PurePosixPath
import base64, binascii, gzip, hashlib, json, os, re, resource, signal, stat, sys
import time, traceback, urllib.parse, urllib.request, zipfile

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
BRANCH = 'research/d13-query22-c0-remaining7-artifact-recovery-ci'
OUTPUT = 'd13-query22-c0-remaining7-artifact-recovery'
REPORT_PREFIX = 'reports/research/d13-query22-c0-remaining7-artifact-recovery'
REPOSITORY = 'taco-jpg/p196-algorithm'
ARTIFACT_ID = 17958274560
ARTIFACT_BYTES = 142640526
ARTIFACT_SHA256 = 'e2a51ee1e42a551d2812d2c373ad50487d8672d0d4533e06c23434c3dd9f0d6d'
MAX_OBJECT_BYTES = 33554432
MAX_SELECTED_BYTES = 167772160
MAX_DIRECTORY_ENTRIES = 20000

def need(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for chunk in iter(lambda: stream.read(1048576), b''):
            h.update(chunk)
    return h.hexdigest()

def fsync_directory(path):
    descriptor = os.open(str(path), os.O_RDONLY | getattr(os, 'O_DIRECTORY', 0))
    try:
        os.fsync(descriptor)
    finally:
        os.close(descriptor)

def atomic_json(path, data, exclusive=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(data, indent=2, sort_keys=True) + '\n').encode('utf-8')
    if exclusive:
        with path.open('xb') as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
    else:
        temporary = path.with_name(path.name + '.temporary')
        with temporary.open('xb') as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    fsync_directory(path.parent)

def relative_file(root, name):
    need(isinstance(name, str) and name and '\\' not in name and '\x00' not in name,
         'Invalid relative path')
    parts = PurePosixPath(name).parts
    need(not PurePosixPath(name).is_absolute() and all(x not in ('', '.', '..') for x in parts),
         'Unsafe relative path')
    path = root
    for part in parts:
        path = path / part
        need(not path.is_symlink(), 'Symlink path rejected')
    need(path.resolve().is_relative_to(root.resolve()), 'Path escaped root')
    return path

def verify_text_pin(pin):
    need(not pin['path'].endswith(('.olean', '.b64', '.gz', '.zip')), 'Object body in metadata inputs')
    path = relative_file(ROOT, pin['path'])
    need(path.is_file() and path.stat().st_size == pin['bytes'], 'Metadata size mismatch')
    need(digest(path) == pin['sha256'], 'Metadata SHA256 mismatch')
    return path

def record_file(path, report):
    raw = path.read_bytes()
    return {'path': path.relative_to(report).as_posix(), 'bytes': len(raw),
            'sha256': hashlib.sha256(raw).hexdigest(),
            'blob': hashlib.sha1(('blob ' + str(len(raw)) + '\0').encode() + raw).hexdigest()}

def deadline(_signum, _frame):
    raise TimeoutError('Transport wall limit reached')

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    max_redirections = 3
    max_repeats = 1

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        parsed = urllib.parse.urlsplit(newurl)
        host = (parsed.hostname or '').lower()
        need(parsed.scheme == 'https' and not parsed.username and not parsed.password,
             'Non-HTTPS or credential-bearing redirect rejected')
        need(host == 'api.github.com' or host.endswith('.blob.core.windows.net')
             or host.endswith('.githubusercontent.com'),
             'Redirect outside official GitHub artifact storage rejected')
        new = super().redirect_request(req, fp, code, msg, headers, newurl)
        if host != 'api.github.com':
            new.remove_header('Authorization')
        return new

def download_once(destination, report, state, plan):
    need(not destination.exists(), 'Archive destination already exists')
    token = os.environ.get('GH_TOKEN', '')
    need(bool(token), 'Missing Actions read token')
    state['archive_download_invocations'] = 1
    state['phase'] = 'ARCHIVE_DOWNLOAD_ENTERED'
    atomic_json(report / 'DOWNLOAD_ENTERED.json',
                {'invocations': 1, 'artifact_id': ARTIFACT_ID, 'sha256': ARTIFACT_SHA256,
                 'bytes': ARTIFACT_BYTES, 'plan_sha256': plan['plan_sha256']}, exclusive=True)
    atomic_json(report / 'RECOVERY_STATE.json', state)
    print(json.dumps({'event': 'archive_download_entered', 'invocations': 1}), flush=True)
    url = ('https://api.github.com/repos/' + REPOSITORY + '/actions/artifacts/'
           + str(ARTIFACT_ID) + '/zip')
    request = urllib.request.Request(url, headers={
        'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
        'X-GitHub-Api-Version': '2022-11-28', 'User-Agent': 'p196-exact-original-byte-recovery'})
    opener = urllib.request.build_opener(SafeRedirect())
    h = hashlib.sha256()
    total = 0
    with opener.open(request, timeout=45) as response, destination.open('xb') as stream:
        need(response.status == 200, 'Artifact response was not HTTP 200')
        length = response.headers.get('Content-Length')
        if length is not None:
            need(int(length) == ARTIFACT_BYTES, 'Artifact Content-Length mismatch')
        for chunk in iter(lambda: response.read(1048576), b''):
            total += len(chunk)
            need(total <= ARTIFACT_BYTES, 'Artifact exceeded exact size')
            h.update(chunk)
            stream.write(chunk)
        stream.flush()
        os.fsync(stream.fileno())
    need(total == ARTIFACT_BYTES and h.hexdigest() == ARTIFACT_SHA256,
         'Archive full size or SHA256 mismatch')
    state['archive_verified'] = {'bytes': total, 'sha256': h.hexdigest()}
    state['phase'] = 'ARCHIVE_AUTHENTICATED'
    atomic_json(report / 'ARCHIVE_VERIFIED.json', state['archive_verified'], exclusive=True)
    atomic_json(report / 'RECOVERY_STATE.json', state)

def selected_members(archive, selected, report):
    infos = archive.infolist()
    need(len(infos) <= MAX_DIRECTORY_ENTRIES, 'Too many ZIP directory entries')
    names = [x.filename for x in infos]
    need(len(names) == len(set(names)), 'Duplicate ZIP member names')
    for name in names:
        parts = PurePosixPath(name).parts
        need(name and '\\' not in name and '\x00' not in name and
             name.rstrip('/') == PurePosixPath(name).as_posix() and
             not PurePosixPath(name).is_absolute() and
             all(x not in ('', '.', '..') for x in parts), 'Unsafe ZIP directory name')
    by_name = {x.filename: x for x in infos}
    result = []
    total = 0
    for item in selected:
        need(item['archive_member'] in by_name, 'Selected original member missing')
        info = by_name[item['archive_member']]
        mode = (info.external_attr >> 16) & 0xffff
        kind = stat.S_IFMT(mode)
        need(not info.is_dir() and kind in (0, stat.S_IFREG), 'Selected member is not a regular file')
        need(not (info.flag_bits & 1), 'Encrypted selected member rejected')
        need(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
             'Unsupported selected ZIP compression')
        need(0 < info.file_size <= MAX_OBJECT_BYTES and info.compress_size > 0,
             'Selected member size outside bound')
        need(0 <= info.header_offset < ARTIFACT_BYTES, 'Selected header offset outside archive')
        total += info.file_size
        result.append((item, info))
    need(total <= MAX_SELECTED_BYTES and len(result) == 5, 'Selected aggregate size or count mismatch')
    index = {'status': 'CENTRAL_DIRECTORY_ONLY', 'entry_count': len(infos),
             'selected': [x['archive_member'] for x in selected],
             'inherited_member_bodies_opened': 0,
             'entries': [{'name': x.filename, 'file_size': x.file_size,
                          'compress_size': x.compress_size, 'CRC': x.CRC,
                          'compress_type': x.compress_type, 'flag_bits': x.flag_bits,
                          'external_attr': x.external_attr, 'header_offset': x.header_offset}
                         for x in infos]}
    atomic_json(report / 'ZIP_INDEX.json', index, exclusive=True)
    return result

def recover_member(archive, item, info, private, report, state):
    index = item['index']
    module = item['module']
    need(module not in state['member_open_invocations'], 'Selected member already entered')
    state['member_open_invocations'][module] = 1
    state['phase'] = 'MEMBER_ENTERED_' + str(index)
    atomic_json(report / ('MEMBER_' + str(index) + '_ENTERED.json'),
                {'module': module, 'member': info.filename, 'invocations': 1,
                 'original_object_sha256': item['object_sha256'],
                 'central_directory_bytes': info.file_size}, exclusive=True)
    atomic_json(report / 'RECOVERY_STATE.json', state)
    raw_path = private / (str(index) + '.olean')
    compressed_path = private / (str(index) + '.olean.gz')
    h = hashlib.sha256()
    git_h = hashlib.sha1(('blob ' + str(info.file_size) + '\0').encode())
    crc, count = 0, 0
    with archive.open(info, 'r') as source, raw_path.open('xb') as raw, compressed_path.open('xb') as packed:
        with gzip.GzipFile(filename='', mode='wb', fileobj=packed, compresslevel=9, mtime=0) as zipper:
            while True:
                chunk = source.read(1048576)
                if not chunk:
                    break
                count += len(chunk)
                need(count <= info.file_size and count <= MAX_OBJECT_BYTES, 'Member exceeded size bound')
                h.update(chunk)
                git_h.update(chunk)
                crc = binascii.crc32(chunk, crc)
                raw.write(chunk)
                zipper.write(chunk)
        raw.flush()
        os.fsync(raw.fileno())
        packed.flush()
        os.fsync(packed.fileno())
    need(count == info.file_size and (crc & 0xffffffff) == info.CRC,
         'Selected ZIP member size or CRC mismatch')
    need(h.hexdigest() == item['object_sha256'], 'Selected original object SHA256 mismatch')
    encoded = base64.encodebytes(compressed_path.read_bytes())
    need(len(encoded) <= 2 * MAX_OBJECT_BYTES, 'Encoded carrier exceeded bound')
    carrier = report / 'recovered-objects' / 'objects' / (module + '.olean.gz.b64')
    carrier.parent.mkdir(parents=True, exist_ok=True)
    with carrier.open('xb') as stream:
        stream.write(encoded)
        stream.flush()
        os.fsync(stream.fileno())
    source_pin = item['source']
    source = verify_text_pin(source_pin)
    source_copy = report / 'recovered-objects' / 'sources' / (module + '.lean')
    source_copy.parent.mkdir(parents=True, exist_ok=True)
    with source_copy.open('xb') as stream:
        stream.write(source.read_bytes())
        stream.flush()
        os.fsync(stream.fileno())
    sidecar = {'module': module, 'index': index, 'original_run_id': 52066065200,
               'original_job_id': 160989835773, 'original_attempt': 1,
               'original_source_commit': '086d3772f0f8578ddd1efb829fb2aaef0cf58f62',
               'original_member': info.filename, 'artifact_id': ARTIFACT_ID,
               'archive_sha256': ARTIFACT_SHA256, 'object_sha256': h.hexdigest(),
               'object_blob': git_h.hexdigest(), 'object_bytes': count, 'zip_crc32': info.CRC,
               'source_sha256': source_pin['sha256'], 'source_blob': source_pin['blob'],
               'source_bytes': source_pin['bytes'], 'source_file': record_file(source_copy, report),
               'encoded_object_file': record_file(carrier, report),
               'gzip_bytes': compressed_path.stat().st_size, 'gzip_sha256': digest(compressed_path),
               'encoding': 'gzip-mtime0-base64-lines', 'compression_level': 9,
               'original_hash_verified': True, 'zip_crc_verified': True,
               'member_open_invocations': 1, 'carrier_roundtrip_decode_invocations': 0,
               'compiler_or_replay_invoked': False, 'new_mathematical_credit': False,
               'provenance': 'Selected bytes from the original authenticated workflow ZIP; original hosted carrier publication failed.'}
    atomic_json(report / 'recovered-objects' / 'objects' / (module + '.json'), sidecar, exclusive=True)
    state['recovered'][module] = sidecar
    state['phase'] = 'MEMBER_VERIFIED_' + str(index)
    atomic_json(report / 'RECOVERY_STATE.json', state)

def main():
    need(os.environ.get('GITHUB_REPOSITORY') == REPOSITORY, 'Repository mismatch')
    need(os.environ.get('GITHUB_REF_NAME') == BRANCH and os.environ.get('GITHUB_EVENT_NAME') == 'push',
         'Recovery branch or event mismatch')
    need(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'No recovery rerun is permitted')
    need(re.fullmatch(r'[0-9a-f]{40}', os.environ.get('GITHUB_SHA', '')), 'Missing recovery commit')
    run_id = os.environ.get('GITHUB_RUN_ID', '')
    need(run_id.isdecimal(), 'Invalid recovery run id')
    plan_path = HERE / 'PLAN.json'
    plan_sha = digest(plan_path)
    need(plan_sha == os.environ.get('PLAN_SHA256'), 'Recovery plan SHA256 mismatch')
    plan = json.loads(plan_path.read_text())
    need(plan['branch'] == BRANCH and plan['artifact']['id'] == ARTIFACT_ID and
         plan['artifact']['size_in_bytes'] == ARTIFACT_BYTES and
         plan['artifact']['sha256'] == ARTIFACT_SHA256, 'Recovery plan artifact binding mismatch')
    need(digest(Path(__file__)) == plan['transport']['sha256'], 'Transport source mismatch')
    inputs_path = verify_text_pin(plan['inputs'])
    inputs = json.loads(inputs_path.read_text())
    for pin in inputs['metadata_files']:
        verify_text_pin(pin)
    master = json.loads(verify_text_pin(inputs['master']).read_text())
    caller = json.loads(verify_text_pin(inputs['caller']).read_text())
    selected = inputs['selected_objects']
    need(len(selected) == 5 and [x['index'] for x in selected] == list(range(5)), 'Selected order mismatch')
    need(master['source_commit'] == inputs['original_candidate'] and master['status'] == 'failed' and
         master['completed_targets'] == [x['module'] for x in selected] and
         master['target_order'] == caller['target_order'], 'Original master binding mismatch')
    for item in selected:
        t = master['targets'][item['module']]
        need(t['status'] == 'passed' and t['object_sha256'] == item['object_sha256'] and
             t['source_sha256'] == item['source']['sha256'] and
             t['object'] == inputs['original_output_root'] + '/' + item['archive_member'],
             'Selected target identity mismatch')
        need(t['source_unchanged'] and t['object_unchanged'] and t['object_unchanged_after_replay']
             and t['strict_object_and_replayed_object_identical'], 'Original identity flags missing')
        for label in ('build', 'replay', 'endpoint_audit'):
            action = t[label]
            need(action['status'] == 'passed' and action['exit_code'] == 0 and
                 action['wall_timeout'] is False, 'Original action did not pass')
    resource.setrlimit(resource.RLIMIT_CPU, (300, 310))
    resource.setrlimit(resource.RLIMIT_AS, (1073741824, 1073741824))
    signal.signal(signal.SIGALRM, deadline)
    signal.alarm(600)
    out = Path(os.environ['RUNNER_TEMP']) / OUTPUT
    need(not out.exists(), 'Recovery output already exists')
    out.mkdir()
    private = out / 'private'
    private.mkdir()
    report = relative_file(ROOT, REPORT_PREFIX + '/' + run_id + '_1_transport')
    need(not report.exists(), 'Recovery report already exists')
    report.mkdir(parents=True)
    state = {'schema': 'p196.remaining7.transport-only-original-recovery.v1',
             'status': 'RUNNING', 'phase': 'METADATA_VERIFIED',
             'recovery_source_commit': os.environ['GITHUB_SHA'],
             'recovery_run_id': int(run_id), 'recovery_attempt': 1,
             'original_run_id': 52066065200, 'original_job_id': 160989835773,
             'original_receipt': inputs['original_receipt'], 'original_master': inputs['master'],
             'original_caller': inputs['caller'], 'plan_sha256': plan_sha,
             'artifact_id': ARTIFACT_ID, 'artifact_sha256': ARTIFACT_SHA256,
             'archive_download_invocations': 0, 'member_open_invocations': {},
             'inherited_member_bodies_opened': 0, 'compiler_calls': 0,
             'checker_calls': 0, 'audit_calls': 0, 'restoration_calls': 0,
             'carrier_roundtrip_decode_invocations': 0, 'recovered': {},
             'accepted_context': None, 'started_unix': time.time()}
    atomic_json(report / 'RECOVERY_INTENT.json', state, exclusive=True)
    atomic_json(report / 'RECOVERY_STATE.json', state)
    try:
        archive_path = private / 'original.zip'
        download_once(archive_path, report, state, {'plan_sha256': plan_sha})
        with zipfile.ZipFile(archive_path, 'r') as archive:
            members = selected_members(archive, selected, report)
            for item, info in members:
                recover_member(archive, item, info, private, report, state)
        need(list(state['recovered']) == [x['module'] for x in selected], 'Recovered prefix incomplete')
        state['status'] = 'FIVE_ORIGINAL_OBJECTS_VERIFIED_TRANSPORT_ONLY'
        state['phase'] = 'COMPLETE'
        atomic_json(report / 'recovered-objects' / 'manifest.json',
                    {'schema': 'p196.original-zip-byte-recovery.v1',
                     'status': state['status'], 'original_master': inputs['master'],
                     'original_caller': inputs['caller'], 'artifact': plan['artifact'],
                     'recovery_source_commit': os.environ['GITHUB_SHA'],
                     'recovery_run_id': int(run_id), 'recovered': state['recovered'],
                     'compiler_or_replay_invoked': False, 'new_mathematical_credit': False,
                     'original_hosted_publication_synthesized': False,
                     'carrier_roundtrip_decode_invocations': 0, 'accepted_context': None},
                    exclusive=True)
    except BaseException as error:
        state['status'] = 'TRANSPORT_RECOVERY_FAILED'
        state['error_type'] = type(error).__name__
        state['error'] = str(error).replace(os.environ.get('GH_TOKEN', '<no-token>'), '<redacted>')
        state['traceback'] = traceback.format_exc().replace(os.environ.get('GH_TOKEN', '<no-token>'), '<redacted>')
        raise
    finally:
        state['completed_unix'] = time.time()
        atomic_json(report / 'RECOVERY_STATE.json', state)
        files = [record_file(p, report) for p in sorted(report.rglob('*'))
                 if p.is_file() and p.name != 'REPORT_FILES.json']
        atomic_json(report / 'REPORT_FILES.json', {'files': files, 'private_archive_published': False})
        signal.alarm(0)
        print(json.dumps({'status': state['status'], 'recovered_modules': list(state['recovered']),
                          'archive_download_invocations': state['archive_download_invocations'],
                          'member_open_invocations': state['member_open_invocations'],
                          'proof_calls': 0}), flush=True)

if __name__ == '__main__':
    main()
