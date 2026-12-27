#!/usr/bin/env python3
"""One local cache materialization and six original ZIP members; no proof execution."""
from pathlib import Path, PurePosixPath
import argparse, base64, binascii, fnmatch, gzip, hashlib, importlib.util, json, os, re
import resource, signal, stat, sys, time, urllib.error, urllib.parse, urllib.request, zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REPOSITORY = 'taco-jpg/p196-algorithm'
OPERATION = 'remaining6-52130021205-exact-six-originals-local01'
GUARD = 'query22_c0_remaining6_original_archive_recovery01'
ARTIFACT_ID = 17985250800
ARTIFACT_BYTES = 151273878
ARTIFACT_SHA256 = 'c1278b9bbef2b25ea98d5e037a2638ec5d547bde9950b69412c58efe1f8704cd'
ORIGINAL_RUN = 52130021205
ORIGINAL_JOB = 161194412166
ORIGINAL_CANDIDATE = '915c9d6eb6e3ad39867baf469dbdd011ce468283'
ORIGINAL_RECEIPT = '555cfb010bfc582ca10b9608c75ee35d01a059d5'
ORIGINAL_LAYOUT = Path('/home/runner/work/_temp/d13-query22-c0-fixed-remaining6-seventeen-zero-successor-source02-chain')
OUTPUT = Path('/tmp/d13-packet-remaining6-recovery/transport01')
MAX_OBJECT_BYTES = 33554432
MAX_SELECTED_BYTES = 201326592
MAX_DIRECTORY_ENTRIES = 20000
CACHE_HOST_PATTERNS = ('chatgpt.com', 'git.chatgpt-team.site',
    'oaisdmntpr*.blob.core.windows.net', 'oaisdmntpr*aws.s3.*.amazonaws.com',
    'oaisdsorpr*.blob.core.windows.net', 'sdmntpr*.oaiusercontent.com')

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
    need(total <= MAX_SELECTED_BYTES and len(result) == 6, 'Selected aggregate size or count mismatch')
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
    sidecar = {'module': module, 'index': index, 'original_run_id': 52130021205,
               'original_job_id': 161194412166, 'original_attempt': 1,
               'original_source_commit': '915c9d6eb6e3ad39867baf469dbdd011ce468283',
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



def exact_pin(path, pin, limit=None):
    need(path.is_file() and not path.is_symlink(), 'Pinned input is not a regular file')
    need(type(pin['bytes']) is int and path.stat().st_size == pin['bytes'], 'Pinned size mismatch')
    if limit is not None:
        need(pin['bytes'] <= limit, 'Pinned input exceeds metadata bound')
    raw = path.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == pin['sha256'] and
         hashlib.sha1(('blob ' + str(len(raw)) + '\0').encode() + raw).hexdigest() == pin['blob'],
         'Pinned SHA256 or Git blob mismatch')
    return raw

def private_document(path, expected_sha256):
    need(re.fullmatch(r'[0-9a-f]{64}', expected_sha256) is not None, 'Missing external document hash')
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 1048576,
         'Private control document is invalid')
    raw = path.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == expected_sha256, 'Private control document mismatch')
    return json.loads(raw), expected_sha256

def read_controls(args):
    plan_path = ROOT / 'PLAN.json'
    need(digest(plan_path) == args.plan_sha256, 'Plan digest mismatch')
    plan = json.loads(plan_path.read_text())
    need(plan['operation_id'] == OPERATION and plan['guard_label'] == GUARD and
         plan['repository'] == REPOSITORY and plan['mode'] == 'LOCAL_TRANSPORT_ONLY',
         'Plan scope mismatch')
    need(plan['artifact']['id'] == ARTIFACT_ID and plan['artifact']['size_in_bytes'] == ARTIFACT_BYTES
         and plan['artifact']['sha256'] == ARTIFACT_SHA256, 'Plan artifact mismatch')
    need(plan['original']['run'] == ORIGINAL_RUN and plan['original']['job'] == ORIGINAL_JOB
         and plan['original']['attempt'] == 1 and plan['original']['candidate'] == ORIGINAL_CANDIDATE
         and plan['original']['receipt'] == ORIGINAL_RECEIPT, 'Plan original identity mismatch')
    need(plan['local_output'] == str(OUTPUT) and plan['original_layout'] == str(ORIGINAL_LAYOUT),
         'Local output scope mismatch')
    exact_pin(Path(__file__), plan['transport'])
    inputs = json.loads(exact_pin(verify_text_pin(plan['inputs']), plan['inputs']))
    for pin in inputs['metadata_files']:
        exact_pin(verify_text_pin(pin), pin)
    qualification = json.loads(exact_pin(verify_text_pin(plan['native_metadata_qualification']),
                                        plan['native_metadata_qualification']))
    need(qualification['status'] == 'PASS_NATIVE_METADATA_ORIGINAL_PUBLICATION_FAILED_BYTES_PENDING'
         and qualification['check_count'] == 1766 and all(x['pass'] for x in qualification['checks'])
         and qualification['object_bytes_pending'] is True
         and qualification['source_commit'] == ORIGINAL_CANDIDATE
         and qualification['receipt_commit'] == ORIGINAL_RECEIPT,
         'Native metadata qualification mismatch')
    master = json.loads(verify_text_pin(inputs['master']).read_text())
    caller = json.loads(verify_text_pin(inputs['caller']).read_text())
    selected = inputs['selected_objects']
    names = [x['module'] for x in selected]
    need(len(selected) == 6 and [x['index'] for x in selected] == list(range(6)), 'Selected order mismatch')
    need(master['status'] == 'passed' and master['source_commit'] == ORIGINAL_CANDIDATE
         and master['target_order'] == caller['target_order'] == master['completed_targets'] == names,
         'Complete original native target order mismatch')
    for item in selected:
        row = master['targets'][item['module']]
        need(row['status'] == 'passed' and row['object_sha256'] == item['object_sha256']
             and row['source_sha256'] == item['source']['sha256']
             and row['object'] == str(ORIGINAL_LAYOUT) + '/' + item['archive_member'],
             'Selected target binding mismatch')
        need(item['archive_member'] == 'payload/lib/' + item['module'].replace('.', '/') + '.olean',
             'Selected member is not its exact original target')
        need(all(row[k] is True for k in ('source_unchanged', 'object_unchanged',
             'object_unchanged_after_replay', 'strict_object_and_replayed_object_identical')),
             'Original object stability missing')
        for label in ('build', 'replay', 'endpoint_audit'):
            action = row[label]
            need(action['status'] == 'passed' and type(action['exit_code']) is int
                 and action['exit_code'] == 0 and action['wall_timeout'] is False,
                 'Original action failed')
    auth, auth_sha = private_document(Path(args.authorization), args.authorization_sha256)
    need(auth['schema'] == 'p196.remaining6.local-recovery-root-authorization.v1'
         and auth['status'] == 'AUTHORIZED_ONCE' and auth['authorized_by'] == '/root'
         and auth['owner'] == '/root/packet_core' and auth['guard_label'] == GUARD
         and auth['guard_consumed'] is True and auth['plan_sha256'] == args.plan_sha256
         and auth['operation_id'] == OPERATION and auth['transport_sha256'] == plan['transport']['sha256']
         and auth['artifact_id'] == ARTIFACT_ID and auth['artifact_sha256'] == ARTIFACT_SHA256
         and auth['artifact_bytes'] == ARTIFACT_BYTES and auth['original_run'] == ORIGINAL_RUN
         and auth['original_job'] == ORIGINAL_JOB and auth['original_attempt'] == 1,
         'Fresh Root authorization mismatch')
    need(auth['budgets'] == plan['new_transport_budgets'], 'Authorized budgets mismatch')
    need(isinstance(auth['root_admission'], dict) and
         re.fullmatch(r'[0-9a-f]{40}', auth['root_admission'].get('blob', '')) and
         re.fullmatch(r'[0-9a-f]{64}', auth['root_admission'].get('sha256', '')),
         'Root admission is unbound')
    return plan, inputs, master, caller, auth_sha

def safe_parents(path):
    for parent in reversed(path.parents):
        need(not parent.is_symlink(), 'Symlink ancestor rejected')
        if parent.exists():
            need(parent.is_dir(), 'Non-directory ancestor rejected')

def new_state(plan, auth_sha, plan_sha):
    return {'schema': 'p196.remaining6.local-original-recovery.v1', 'status': 'RUNNING',
        'phase': 'METADATA_VERIFIED', 'operation_id': OPERATION, 'guard_label': GUARD,
        'plan_sha256': plan_sha, 'root_authorization_sha256': auth_sha,
        'artifact_id': ARTIFACT_ID, 'artifact_sha256': ARTIFACT_SHA256,
        'original_run_id': ORIGINAL_RUN, 'original_job_id': ORIGINAL_JOB,
        'original_attempt': 1, 'original_candidate': ORIGINAL_CANDIDATE,
        'original_receipt': ORIGINAL_RECEIPT, 'original_publication_exit_code': 1,
        'original_hosted_publication_synthesized': False,
        'provider_archive_download_invocations': 1, 'cache_materialization_invocations': 0,
        'extraction_invocations': 0, 'member_open_invocations': {}, 'recovered': {},
        'inherited_member_bodies_opened': 0, 'compiler_calls': 0, 'checker_calls': 0,
        'audit_calls': 0, 'restoration_calls': 0, 'solver_calls': 0, 'ref_actions': 0,
        'publication_helper_main_invocations': 0, 'publication_api_new_target_invocations': 0,
        'carrier_roundtrip_decode_invocations': 0, 'accepted_context': None,
        'started_unix': time.time()}

def cache_url(url):
    need(isinstance(url, str) and len(url) <= 32768, 'Invalid cached file URL')
    parsed = urllib.parse.urlsplit(url)
    host = (parsed.hostname or '').lower()
    need(parsed.scheme == 'https' and not parsed.username and not parsed.password
         and parsed.port in (None, 443) and not parsed.fragment
         and any(fnmatch.fnmatchcase(host, pattern) for pattern in CACHE_HOST_PATTERNS),
         'Cached file URL is outside the exact allowed transport hosts')
    return host

def file_reference(response):
    value = response
    for _ in range(12):
        if isinstance(value, dict) and 'artifact_id' in value and 'file_uri' in value:
            break
        if isinstance(value, dict) and isinstance(value.get('structuredContent'), dict):
            value = value['structuredContent']
        elif isinstance(value, dict) and isinstance(value.get('content'), list):
            texts = [x['text'] for x in value['content'] if x.get('type') == 'text']
            need(len(texts) == 1, 'Ambiguous tool file reference')
            value = json.loads(texts[0])
        else:
            raise ValueError('No exact tool file reference')
    need(value.get('artifact_id') == ARTIFACT_ID and isinstance(value.get('file_uri'), dict),
         'Wrong tool artifact identity')
    ref = value['file_uri']
    need(isinstance(ref.get('file_id'), str) and ref['file_id'] and
         value.get('file_name') == 'remaining6-52130021205-original.zip', 'Unexpected file reference')
    cache_url(ref['download_url'])
    return value, ref

class CacheRedirect(urllib.request.HTTPRedirectHandler):
    max_redirections = 3
    max_repeats = 1

    def __init__(self):
        self.hops = []

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        host = cache_url(newurl)
        need(len(self.hops) < 3, 'Too many cache redirects')
        self.hops.append({'host': host, 'status': code})
        new = super().redirect_request(req, fp, code, msg, headers, newurl)
        for key in ('Authorization', 'Cookie', 'Proxy-Authorization'):
            new.remove_header(key)
        return new

def retain_archive(report, archive_path, state):
    data = {'archive_present': archive_path.is_file(), 'retained': True,
            'private_local_path': str(archive_path), 'file_id': state.get('cached_file_id'),
            'expected_bytes': ARTIFACT_BYTES, 'expected_sha256': ARTIFACT_SHA256,
            'verified': False, 'member_bodies_opened_by_retention': 0,
            'provider_downloads_added': 0, 'cache_materializations_added': 0}
    if archive_path.is_file():
        data['actual_bytes'] = archive_path.stat().st_size
        data['actual_sha256'] = digest(archive_path)
        data['verified'] = (data['actual_bytes'] == ARTIFACT_BYTES and
                            data['actual_sha256'] == ARTIFACT_SHA256)
    atomic_json(report / 'ARCHIVE_RETENTION.json', data)

def materialize(args, plan, inputs, master, caller, auth_sha):
    reservation, reservation_sha = private_document(Path(args.provider_reservation),
                                                    args.provider_reservation_sha256)
    need(reservation['status'] == 'CONSUMED_BEFORE_PROVIDER_DISPATCH'
         and reservation['owner'] == '/root/packet_core' and reservation['operation_id'] == OPERATION
         and reservation['guard_label'] == GUARD and reservation['plan_sha256'] == args.plan_sha256
         and reservation['root_authorization_sha256'] == auth_sha
         and reservation['artifact_id'] == ARTIFACT_ID and reservation['budget_remaining'] == 0
         and reservation['actual_requests_entered'] == 1, 'Provider reservation mismatch')
    safe_parents(OUTPUT)
    need(not OUTPUT.exists() and not OUTPUT.is_symlink(), 'Recovery output already exists')
    OUTPUT.mkdir()
    private, report = OUTPUT / 'private', OUTPUT / 'report'
    private.mkdir(); report.mkdir()
    state = new_state(plan, auth_sha, args.plan_sha256)
    state['provider_reservation_sha256'] = reservation_sha
    state['phase'] = 'CACHE_MATERIALIZATION_ENTERED'
    state['cache_materialization_invocations'] = 1
    state['bytes_received'] = 0
    archive_path = private / 'original.zip'
    atomic_json(report / 'MATERIALIZATION_ENTERED.json', state, exclusive=True)
    atomic_json(report / 'RECOVERY_STATE.json', state)
    try:
        response, response_sha = private_document(Path(args.provider_response), args.provider_response_sha256)
        body, ref = file_reference(response)
        state['provider_response_sha256'] = response_sha
        state['cached_file_id'] = ref['file_id']
        atomic_json(report / 'CACHED_FILE_REFERENCE.json', {
            'artifact_id': ARTIFACT_ID, 'file_id': ref['file_id'], 'file_name': body['file_name'],
            'mime_type': body.get('mime_type'), 'url_host': cache_url(ref['download_url']),
            'full_response_sha256': response_sha, 'signed_url_published': False}, exclusive=True)
        redirects = CacheRedirect()
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), redirects)
        request = urllib.request.Request(ref['download_url'], headers={
            'User-Agent': 'p196-exact-cached-original-materialization'})
        h = hashlib.sha256()
        with archive_path.open('xb') as stream:
            try:
                with opener.open(request, timeout=45) as received:
                    need(received.status == 200, 'Cache response was not HTTP 200')
                    length = received.headers.get('Content-Length')
                    if length is not None:
                        need(int(length) == ARTIFACT_BYTES, 'Cache Content-Length mismatch')
                    while True:
                        chunk = received.read(min(1048576, ARTIFACT_BYTES - state['bytes_received'] + 1))
                        if not chunk:
                            break
                        need(state['bytes_received'] + len(chunk) <= ARTIFACT_BYTES, 'Archive exceeds exact size')
                        stream.write(chunk); stream.flush(); os.fsync(stream.fileno())
                        h.update(chunk); state['bytes_received'] += len(chunk)
            finally:
                stream.flush(); os.fsync(stream.fileno())
        need(state['bytes_received'] == ARTIFACT_BYTES and h.hexdigest() == ARTIFACT_SHA256,
             'Full original archive authentication failed')
        state['cache_redirects'] = redirects.hops
        state['archive_verified'] = {'bytes': ARTIFACT_BYTES, 'sha256': ARTIFACT_SHA256}
        state['status'] = 'ARCHIVE_AUTHENTICATED_EXTRACTION_NOT_ENTERED'
        state['phase'] = 'ARCHIVE_AUTHENTICATED'
        atomic_json(report / 'ARCHIVE_VERIFIED.json', state['archive_verified'], exclusive=True)
    except BaseException as error:
        state['status'] = 'CACHE_MATERIALIZATION_FAILED_NO_RETRY'
        state['error_type'] = type(error).__name__
        state['error_detail'] = 'Private URL and response details deliberately excluded.'
        if isinstance(error, urllib.error.HTTPError):
            state['http_status'] = error.code
        raise
    finally:
        retain_archive(report, archive_path, state)
        state['materialization_finished_unix'] = time.time()
        atomic_json(report / 'RECOVERY_STATE.json', state)

def copy_exact(source, destination, expected_sha, expected_bytes):
    need(source.is_file() and not source.is_symlink() and source.stat().st_size == expected_bytes,
         'Copy input size or type mismatch')
    destination.parent.mkdir(parents=True, exist_ok=True)
    h, count = hashlib.sha256(), 0
    with source.open('rb') as inp, destination.open('xb') as out:
        for chunk in iter(lambda: inp.read(1048576), b''):
            count += len(chunk)
            need(count <= expected_bytes, 'Copy size exceeded')
            h.update(chunk); out.write(chunk)
        out.flush(); os.fsync(out.fileno())
    need(count == expected_bytes and h.hexdigest() == expected_sha, 'Copy identity mismatch')
    fsync_directory(destination.parent)

def stage_original_layout(inputs, report):
    safe_parents(ORIGINAL_LAYOUT)
    need(not ORIGINAL_LAYOUT.exists() and not ORIGINAL_LAYOUT.is_symlink(), 'Original-layout staging already exists')
    ORIGINAL_LAYOUT.mkdir(parents=True)
    staged = []
    for item in inputs['native_layout_metadata']:
        source = verify_text_pin(item['pin'])
        destination = relative_file(ORIGINAL_LAYOUT, item['relative'])
        copy_exact(source, destination, item['pin']['sha256'], item['pin']['bytes'])
        staged.append({'relative': item['relative'], 'pin': item['pin']})
    for item in inputs['selected_objects']:
        source = verify_text_pin(item['source'])
        relative = 'payload/sources/' + item['module'].replace('.', '/') + '.lean'
        copy_exact(source, relative_file(ORIGINAL_LAYOUT, relative), item['source']['sha256'], item['source']['bytes'])
        staged.append({'relative': relative, 'pin': item['source']})
    atomic_json(report / 'ORIGINAL_LAYOUT_METADATA.json', {
        'root': str(ORIGINAL_LAYOUT), 'files': staged, 'original_record_bytes_changed': False,
        'inherited_object_bodies_staged': 0}, exclusive=True)

def validate_recovered_with_exact_api(inputs, master, caller, state, report, private):
    pin = inputs['publication_api']
    path = verify_text_pin(pin)
    exact_pin(path, pin)
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location('remaining6_exact_caller_publication_api', path)
    api = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(api)
    need(api.TEXT_LIMIT == 8388608 and api.OBJECT_LIMIT == MAX_OBJECT_BYTES, 'Original limits changed')
    ctx = api.Inputs(ORIGINAL_LAYOUT)
    need(ctx.document('source_pins.json', inputs['caller']['sha256']) == caller, 'Exact caller API mismatch')
    need(ctx.document('strict-object-verification.json', inputs['master']['sha256']) == master,
         'Exact master API mismatch')
    verified = []
    for item in inputs['selected_objects']:
        sidecar = state['recovered'][item['module']]
        obj = relative_file(ORIGINAL_LAYOUT, item['archive_member'])
        copy_exact(private / (str(item['index']) + '.olean'), obj,
                   item['object_sha256'], sidecar['object_bytes'])
        state['publication_api_new_target_invocations'] += 1
        atomic_json(report / ('API_' + str(item['index']) + '_ENTERED.json'), {
            'module': item['module'], 'function': 'new_target', 'invocations': 1,
            'helper_main_invocations': 0, 'compiler_calls': 0}, exclusive=True)
        atomic_json(report / 'RECOVERY_STATE.json', state)
        result = api.new_target(ctx, caller, master, item['module'])
        need(result is not None and result['kind'] == 'new_target_already_verified',
             'Unchanged publication API did not qualify the recovered target')
        need(ctx.watched[obj][0] == sidecar['object_sha256'] and
             ctx.watched[obj][1] == sidecar['object_bytes'], 'API object identity differs')
        verified.append({'module': item['module'], 'kind': result['kind'],
                         'selector': result['selector'], 'axioms': result['axioms'],
                         'object_sha256': sidecar['object_sha256'], 'object_bytes': sidecar['object_bytes']})
    ctx.unchanged()
    atomic_json(report / 'PUBLICATION_API_QUALIFICATION.json', {
        'status': 'PASS_UNCHANGED_NEW_TARGET_API_EXACT_CALLER_EXCEPTION', 'api': pin,
        'results': verified, 'helper_main_invocations': 0, 'encoder_invocations': 0,
        'compiler_calls': 0, 'replay_calls': 0, 'audit_calls': 0,
        'original_publication_exit_code': 1, 'original_hosted_publication_synthesized': False}, exclusive=True)

def extract(args, plan, inputs, master, caller, auth_sha):
    report, private = OUTPUT / 'report', OUTPUT / 'private'
    safe_parents(report)
    need(OUTPUT.is_dir() and not OUTPUT.is_symlink() and not report.is_symlink() and
         not private.is_symlink(), 'Missing exact recovery output')
    state = json.loads((report / 'RECOVERY_STATE.json').read_text())
    need(state['status'] == 'ARCHIVE_AUTHENTICATED_EXTRACTION_NOT_ENTERED'
         and state['plan_sha256'] == args.plan_sha256 and state['root_authorization_sha256'] == auth_sha
         and state['cache_materialization_invocations'] == 1 and state['extraction_invocations'] == 0
         and state['member_open_invocations'] == {} and state['recovered'] == {},
         'Extraction is not a fresh authorized phase')
    state['extraction_invocations'] = 1
    state['phase'] = 'EXTRACTION_ENTERED'
    atomic_json(report / 'EXTRACTION_ENTERED.json', state, exclusive=True)
    atomic_json(report / 'RECOVERY_STATE.json', state)
    archive_path = private / 'original.zip'
    try:
        need(archive_path.is_file() and not archive_path.is_symlink()
             and archive_path.stat().st_size == ARTIFACT_BYTES and digest(archive_path) == ARTIFACT_SHA256,
             'Retained archive integrity mismatch')
        stage_original_layout(inputs, report)
        with zipfile.ZipFile(archive_path, 'r') as archive:
            members = selected_members(archive, inputs['selected_objects'], report)
            for item, info in members:
                recover_member(archive, item, info, private, report, state)
        need(list(state['recovered']) == [x['module'] for x in inputs['selected_objects']],
             'Recovered exact six-target order mismatch')
        validate_recovered_with_exact_api(inputs, master, caller, state, report, private)
        state['status'] = 'SIX_ORIGINAL_OBJECTS_VERIFIED_TRANSPORT_ONLY'
        state['phase'] = 'COMPLETE'
        atomic_json(report / 'recovered-objects' / 'manifest.json', {
            'schema': 'p196.original-zip-byte-recovery.v1', 'status': state['status'],
            'original_run': ORIGINAL_RUN, 'original_job': ORIGINAL_JOB, 'original_attempt': 1,
            'original_receipt': ORIGINAL_RECEIPT, 'original_master': inputs['master'],
            'original_caller': inputs['caller'], 'artifact': plan['artifact'],
            'plan_sha256': args.plan_sha256, 'root_authorization_sha256': auth_sha,
            'recovered': state['recovered'], 'original_publication_exit_code': 1,
            'original_hosted_publication_synthesized': False, 'compiler_or_replay_invoked': False,
            'new_mathematical_credit': False, 'carrier_roundtrip_decode_invocations': 0,
            'accepted_context': None}, exclusive=True)
    except BaseException as error:
        state['status'] = 'SELECTED_MEMBER_RECOVERY_FAILED_NO_RETRY'
        state['error_type'] = type(error).__name__
        state['error_detail'] = str(error)
        raise
    finally:
        retain_archive(report, archive_path, state)
        state['extraction_finished_unix'] = time.time()
        atomic_json(report / 'RECOVERY_STATE.json', state)
        records = [record_file(p, report) for p in sorted(report.rglob('*'))
                   if p.is_file() and p.name != 'REPORT_FILES.json']
        atomic_json(report / 'REPORT_FILES.json', {'files': records,
                    'original_archive_retained_privately': True, 'signed_url_published': False})

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('phase', choices=('materialize', 'extract'))
    for name in ('plan-sha256', 'authorization', 'authorization-sha256'):
        parser.add_argument('--' + name, required=True)
    for name in ('provider-reservation', 'provider-reservation-sha256', 'provider-response', 'provider-response-sha256'):
        parser.add_argument('--' + name)
    args = parser.parse_args()
    if args.phase == 'materialize':
        need(all(getattr(args, k.replace('-', '_')) for k in ('provider-reservation',
             'provider-reservation-sha256', 'provider-response', 'provider-response-sha256')),
             'Missing already-consumed provider receipt')
    resource.setrlimit(resource.RLIMIT_CPU, (300, 310))
    resource.setrlimit(resource.RLIMIT_AS, (1073741824, 1073741824))
    signal.signal(signal.SIGALRM, deadline)
    signal.alarm(600)
    try:
        controls = read_controls(args)
        if args.phase == 'materialize':
            materialize(args, *controls)
        else:
            extract(args, *controls)
        print(json.dumps({'status': 'PHASE_COMPLETE', 'phase': args.phase,
                          'operation_id': OPERATION, 'proof_calls': 0}), flush=True)
    except BaseException as error:
        print(json.dumps({'status': 'PHASE_FAILED_NO_RETRY', 'phase': args.phase,
                          'error_type': type(error).__name__, 'proof_calls': 0}), flush=True)
        return 1
    finally:
        signal.alarm(0)
    return 0

if __name__ == '__main__':
    sys.exit(main())
