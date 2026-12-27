#!/usr/bin/env python3
"""One guarded archive acquisition; two original objects and publication qualification only."""
from pathlib import Path, PurePosixPath
import base64, binascii, gzip, hashlib, importlib.util, json, os, re, resource, signal, stat, sys
import time, urllib.error, urllib.parse, urllib.request, zipfile
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE
REPO = HERE.parents[2]
REPOSITORY = 'taco-jpg/p196-algorithm'
BRANCH = 'research/d13-query22-reviewed-remaining45-publication-recovery-source02-ci'
OUTPUT = 'd13-query22-reviewed-remaining45-publication-recovery-source02'
REPORT_PREFIX = 'reports/research/d13-query22-reviewed-remaining45-publication-recovery-source02'
OPERATION = 'remaining45-52171125123-exact-two-originals-publication-recovery02'
GUARD = 'query22_reviewed_remaining45_publication_recovery02'
ARTIFACT_ID = 18001331476
ARTIFACT_BYTES = 155209265
ARTIFACT_SHA256 = '1ed58707cb9413daed1963bb1a8d392043492a5265679c3be2d4d61bdc7eed9f'
ORIGINAL_RUN = 52171125123
ORIGINAL_JOB = 161326247585
ORIGINAL_CANDIDATE = '0abceb96d4ac29d3842c4c8785b2479125a49a08'
ORIGINAL_RECEIPT = 'cb91c88960ffef1f7037a95b4ff1b35dece23918'
ORIGINAL_LAYOUT = Path('/home/runner/work/_temp/d13-query22-reviewed-remaining45-seventeen-one-depth-twelve-source02-chain')
MAX_OBJECT_BYTES = 33554432
MAX_SELECTED_BYTES = 67108864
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
    need(total <= MAX_SELECTED_BYTES and len(result) == 2, 'Selected aggregate size or count mismatch')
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
    sidecar = {'module': module, 'index': index, 'original_run_id': ORIGINAL_RUN,
               'original_job_id': ORIGINAL_JOB, 'original_attempt': 1,
               'original_source_commit': ORIGINAL_CANDIDATE,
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

def safe_parents(path):
    for parent in reversed(path.parents):
        need(not parent.is_symlink(), 'Symlink ancestor rejected')
        if parent.exists():
            need(parent.is_dir(), 'Non-directory ancestor rejected')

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
    original_pin, current_pin = inputs['publication_original_api'], inputs['publication_recovery_api']
    original_path, current_path = verify_text_pin(original_pin), verify_text_pin(current_pin)
    old_raw, new_raw = exact_pin(original_path, original_pin), exact_pin(current_path, current_pin)
    before = b'need(sum(len(pins["targets"][n]["endpoints"]) for n in selections) == 84,'
    after = b'need(sum(len(pins["targets"][n]["endpoints"]) for n in selections) == 81,'
    need(old_raw.count(before) == new_raw.count(after) == 1
         and old_raw.replace(before, after) == new_raw
         and new_raw.replace(after, before) == old_raw, 'Recovery helper exact inverse mismatch')
    sys.dont_write_bytecode = True
    old_spec = importlib.util.spec_from_file_location('original45_publication_api', original_path)
    original_api = importlib.util.module_from_spec(old_spec)
    old_spec.loader.exec_module(original_api)
    new_spec = importlib.util.spec_from_file_location('recovery45_publication_api', current_path)
    api = importlib.util.module_from_spec(new_spec)
    new_spec.loader.exec_module(api)
    need(api.TEXT_LIMIT == original_api.TEXT_LIMIT == 8388608 and
         api.OBJECT_LIMIT == original_api.OBJECT_LIMIT == MAX_OBJECT_BYTES, 'Original limits changed')
    ctx = api.Inputs(ORIGINAL_LAYOUT)
    args = SimpleNamespace(caller_envelope_sha256=inputs['envelope']['sha256'],
                           pins_sha256=inputs['caller']['sha256'], recovered=[],
                           source_commit=ORIGINAL_CANDIDATE)
    state['publication_envelope_bind_invocations'] = 1
    atomic_json(report / 'ENVELOPE_BIND_ENTERED.json', {
        'original_api': original_pin, 'recovery_api': current_pin,
        'existing_envelope': inputs['envelope'], 'invocations': 1,
        'existing_envelope_replaced': False, 'reporter_invocations': 0}, exclusive=True)
    atomic_json(report / 'RECOVERY_STATE.json', state)
    envelope = original_api.bind_publication_envelope(ctx, args)
    need(envelope is not None, 'Original envelope not bound')
    need(ctx.document('source_pins.json', inputs['caller']['sha256']) == caller, 'Exact caller API mismatch')
    need(ctx.document('strict-object-verification.json', inputs['master']['sha256']) == master,
         'Exact master API mismatch')
    state['corrected_caller_validation_invocations'] = 1
    atomic_json(report / 'CALLER_VALIDATION_ENTERED.json', {
        'recovery_api': current_pin, 'invocations': 1, 'selected_count': 45,
        'endpoint_count': 81, 'original_helper_count_literal': 84}, exclusive=True)
    atomic_json(report / 'RECOVERY_STATE.json', state)
    api.validate_enveloped_caller(ctx, caller, envelope, caller['target_order'], args)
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
        'status': 'PASS_UNCHANGED_NEW_TARGET_AND_EXACT81_CALLER_VALIDATION',
        'original_api': original_pin, 'recovery_api': current_pin,
        'existing_envelope': inputs['envelope'], 'existing_envelope_replaced': False,
        'results': verified, 'selected_original_targets': 2, 'original_endpoint_audits': 8,
        'helper_main_invocations': 0, 'reporter_invocations': 0, 'encoder_invocations': 0,
        'compiler_calls': 0, 'replay_calls': 0, 'audit_calls': 0,
        'original_publication_exit_code': 1, 'original_hosted_publication_synthesized': False}, exclusive=True)

def read_controls(plan_sha):
    plan_path = ROOT / 'PLAN.json'
    need(digest(plan_path) == plan_sha, 'Plan digest mismatch')
    plan = json.loads(plan_path.read_text())
    need(plan['operation_id'] == OPERATION and plan['guard_label'] == GUARD and
         plan['repository'] == REPOSITORY and plan['mode'] == 'HOSTED_PUBLICATION_RECOVERY_ONLY',
         'Plan scope mismatch')
    need(plan['artifact']['id'] == ARTIFACT_ID and plan['artifact']['size_in_bytes'] == ARTIFACT_BYTES
         and plan['artifact']['sha256'] == ARTIFACT_SHA256, 'Plan artifact mismatch')
    need(plan['original']['run'] == ORIGINAL_RUN and plan['original']['job'] == ORIGINAL_JOB
         and plan['original']['attempt'] == 1 and plan['original']['candidate'] == ORIGINAL_CANDIDATE
         and plan['original']['receipt'] == ORIGINAL_RECEIPT, 'Plan original identity mismatch')
    need(plan['branch'] == BRANCH and plan['runner_output_name'] == OUTPUT and
         plan['report_prefix'] == REPORT_PREFIX and plan['original_layout'] == str(ORIGINAL_LAYOUT),
         'Hosted output scope mismatch')
    exact_pin(Path(__file__), plan['transport'])
    inputs = json.loads(exact_pin(verify_text_pin(plan['inputs']), plan['inputs']))
    for pin in inputs['metadata_files']:
        limit = 9180194 if pin == inputs['caller'] else 8388608
        exact_pin(verify_text_pin(pin), pin, limit)
    qualification = json.loads(exact_pin(verify_text_pin(inputs['metadata_capture']), inputs['metadata_capture']))
    need(qualification['status'] == 'SAVED_NATIVE_METADATA_MATCHES_BYTES_PENDING'
         and qualification['check_count'] == 1933 and all(x['pass'] for x in qualification['checks'])
         and qualification['failures'] == [] and qualification['accepted_targets'] == 0
         and qualification['original']['candidate'] == ORIGINAL_CANDIDATE
         and qualification['original']['receipt'] == ORIGINAL_RECEIPT
         and qualification['original_counts'] == {'log': 1, 'carrier': 0, 'decode': 0},
         'Captured native metadata mismatch')
    master = json.loads(verify_text_pin(inputs['master']).read_text())
    caller = json.loads(verify_text_pin(inputs['caller']).read_text())
    envelope = json.loads(verify_text_pin(inputs['envelope']).read_text())
    selected = inputs['selected_objects']
    names = [x['module'] for x in selected]
    need(len(selected) == 2 and [x['index'] for x in selected] == [0, 1], 'Selected order mismatch')
    need(master['status'] == 'failed' and master['source_commit'] == ORIGINAL_CANDIDATE
         and master['completed_utc'] and master['target_order'] == caller['target_order']
         and len(caller['target_order']) == 45 and len(set(caller['target_order'])) == 45
         and master['completed_targets'] == names == caller['target_order'][:2]
         and master['blocked_targets'] == caller['target_order'][3:]
         and master['targets'][caller['target_order'][2]]['status'] == 'failed',
         'Original two-target completed prefix or failed suffix mismatch')
    need(master['target_source_bindings'] == caller['targets']
         and master['manifest_sha256'] == inputs['caller']['sha256']
         and master['branch'] == caller['branch']
         and master['compiler_sha256'] == caller['expected_compiler_sha256']
         and master['checker_sha256'] == caller['expected_checker_sha256']
         and master['checker_commit'] == caller['checker_source_commit'],
         'Original master/caller provenance mismatch')
    need(all(master[k] is False for k in ('dependency_compilation',
         'dependency_replays_repeated', 'old_receipts_rebound')), 'Original dependency actions changed')
    need(envelope['target_order'] == caller['target_order']
         and envelope['endpoint_audit_count'] == 81
         and sum(len(caller['targets'][n]['endpoints']) for n in caller['target_order']) == 81
         and envelope['source_pins']['sha256'] == inputs['caller']['sha256']
         and envelope['source_pins']['bytes'] == inputs['caller']['bytes'] == 9180194
         and envelope['source_pins']['blob'] == inputs['caller']['blob'],
         'Original exact caller envelope mismatch')
    need(sum(len(caller['targets'][n]['endpoints']) for n in names) == 8
         and inputs['archive_member_body_allowlist'] == [x['archive_member'] for x in selected],
         'Two-original byte selection mismatch')
    original_api, recovery_api = inputs['publication_original_api'], inputs['publication_recovery_api']
    need(all(caller['publication_helper'][k] == original_api[k] == envelope['publication_helper'][k]
             for k in ('blob', 'sha256', 'bytes'))
         and original_api['blob'] == 'ba86c80216937fd5138f14e2eb91f051fe263a60'
         and recovery_api['blob'] == '1fef0cb32ae9e57dd3d37caed59149f11eddd891',
         'Original/recovery helper identity relationship mismatch')
    before = b'need(sum(len(pins["targets"][n]["endpoints"]) for n in selections) == 84,'
    after = b'need(sum(len(pins["targets"][n]["endpoints"]) for n in selections) == 81,'
    old_raw = exact_pin(verify_text_pin(original_api), original_api)
    new_raw = exact_pin(verify_text_pin(recovery_api), recovery_api)
    need(old_raw.count(before) == new_raw.count(after) == 1
         and old_raw.replace(before, after) == new_raw
         and new_raw.replace(after, before) == old_raw, 'Helper full inverse mismatch')
    old_reporter = exact_pin(verify_text_pin(inputs['reporter_original']), inputs['reporter_original'])
    new_reporter = exact_pin(verify_text_pin(inputs['reporter_binding_only']), inputs['reporter_binding_only'])
    stale = b'418cc409b7ed435f51504d51b04834d36fed9761f2d6dfbad2c4d6615f70a829'
    actual = original_api['sha256'].encode('ascii')
    need(old_reporter.count(stale) == new_reporter.count(actual) == 1
         and old_reporter.replace(stale, actual) == new_reporter
         and new_reporter.replace(actual, stale) == old_reporter,
         'Documentary reporter binding-only inverse mismatch')
    for item in selected:
        row, binding = master['targets'][item['module']], caller['targets'][item['module']]
        need(row['status'] == 'passed' and row['stage'] == 'complete'
             and row['object_sha256'] == item['object_sha256']
             and row['source_sha256'] == binding['source_sha256'] == item['source']['sha256']
             and binding['source_blob'] == item['source']['blob']
             and binding['source_bytes'] == item['source']['bytes']
             and row['endpoints'] == binding['endpoints'] == item['endpoints']
             and row['object'] == str(ORIGINAL_LAYOUT) + '/' + item['archive_member'],
             'Selected original target binding mismatch')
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
    prior = json.loads(exact_pin(verify_text_pin(inputs['closed_state']), inputs['closed_state']))
    need(prior['status'] == 'CLOSED1_0_0_PUBLICATION_FAILED_TWO_NATIVE_COMPLETIONS_REQUIRE_SEPARATE_BYTE_RECOVERY'
         and prior['closed_counts'] == {'log': 1, 'carrier': 0, 'decode': 0}
         and prior['counts']['accepted_targets'] == 0 and prior['current_original_authority'] is False
         and prior['run_id'] == ORIGINAL_RUN and prior['job_id'] == ORIGINAL_JOB,
         'Closed original custody qualification differs')
    artifact = json.loads(exact_pin(verify_text_pin(inputs['artifact_metadata']), inputs['artifact_metadata']))['artifact']
    need(artifact['id'] == ARTIFACT_ID and artifact['size_in_bytes'] == ARTIFACT_BYTES
         and artifact['digest'] == 'sha256:' + ARTIFACT_SHA256 and artifact['expired'] is False
         and artifact['workflow_run']['id'] == ORIGINAL_RUN
         and artifact['workflow_run']['head_sha'] == ORIGINAL_CANDIDATE,
         'Saved original artifact metadata differs')
    need(plan['guard_consumed'] is False and
         plan['new_transport_budgets']['archive_download_invocations'] == 1
         and plan['new_transport_budgets']['selected_member_body_opens'] == 2
         and plan['new_transport_budgets']['publication_api_new_target_calls'] == 2
         and plan['new_transport_budgets']['reporter_calls'] == 0,
         'Distinct hosted recovery plan mismatch')
    return plan, inputs, master, caller, prior


def retain_archive(report, archive_path, state):
    data = {'archive_present': archive_path.is_file(), 'retained': True,
            'private_local_path': str(archive_path), 'artifact_id': ARTIFACT_ID,
            'expected_bytes': ARTIFACT_BYTES, 'expected_sha256': ARTIFACT_SHA256,
            'verified': False, 'member_bodies_opened_by_retention': 0,
            'provider_downloads_added': 0, 'cache_materializations_added': 0}
    if archive_path.is_file():
        data['actual_bytes'] = archive_path.stat().st_size
        data['actual_sha256'] = digest(archive_path)
        data['verified'] = (data['actual_bytes'] == ARTIFACT_BYTES and
                            data['actual_sha256'] == ARTIFACT_SHA256)
    atomic_json(report / 'ARCHIVE_RETENTION.json', data)

def main():
    need(os.environ.get('GITHUB_REPOSITORY') == REPOSITORY, 'Repository mismatch')
    need(os.environ.get('GITHUB_REF_NAME') == BRANCH and os.environ.get('GITHUB_EVENT_NAME') == 'push',
         'Recovery branch or event mismatch')
    need(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'No recovery rerun is permitted')
    need(re.fullmatch(r'[0-9a-f]{40}', os.environ.get('GITHUB_SHA', '')), 'Missing recovery commit')
    run_id = os.environ.get('GITHUB_RUN_ID', '')
    need(run_id.isdecimal() and int(run_id) != ORIGINAL_RUN, 'Invalid or reused recovery run id')
    plan_sha = os.environ.get('PLAN_SHA256', '')
    need(re.fullmatch(r'[0-9a-f]{64}', plan_sha), 'Missing exact plan hash')
    plan, inputs, master, caller, prior = read_controls(plan_sha)
    resource.setrlimit(resource.RLIMIT_CPU, (300, 310))
    resource.setrlimit(resource.RLIMIT_AS, (1073741824, 1073741824))
    signal.signal(signal.SIGALRM, deadline)
    signal.alarm(600)
    out = Path(os.environ['RUNNER_TEMP']) / OUTPUT
    safe_parents(out)
    need(not out.exists(), 'Recovery output already exists')
    out.mkdir()
    private = out / 'private'
    private.mkdir()
    report = relative_file(REPO, REPORT_PREFIX + '/' + run_id + '_1_transport')
    need(not report.exists(), 'Recovery report already exists')
    report.mkdir(parents=True)
    state = {'schema': 'p196.remaining45.hosted-publication-recovery.v1',
             'status': 'RUNNING', 'phase': 'METADATA_VERIFIED',
             'operation_id': OPERATION, 'guard_label': GUARD,
             'recovery_source_commit': os.environ['GITHUB_SHA'],
             'recovery_run_id': int(run_id), 'recovery_attempt': 1,
             'original_run_id': ORIGINAL_RUN, 'original_job_id': ORIGINAL_JOB,
             'original_attempt': 1, 'original_candidate': ORIGINAL_CANDIDATE,
             'original_receipt': ORIGINAL_RECEIPT, 'original_master': inputs['master'],
             'original_caller': inputs['caller'], 'original_envelope': inputs['envelope'],
             'plan_sha256': plan_sha, 'artifact_id': ARTIFACT_ID, 'artifact_sha256': ARTIFACT_SHA256,
             'original_native_gate_status': 'failed', 'original_native_completed_targets': 2,
             'original_native_completed_audits': 8, 'original_failed_target_index': 2,
             'original_blocked_targets': 42, 'original_publication_exit_code': 1,
             'original_hosted_publication_synthesized': False,
             'prior_original_custody': {'state': inputs['closed_state'],
                 'log': 1, 'carrier': 0, 'decode': 0, 'permanently_closed': True},
             'archive_download_invocations': 0, 'extraction_invocations': 0,
             'member_open_invocations': {}, 'inherited_member_bodies_opened': 0,
             'compiler_calls': 0, 'checker_calls': 0, 'audit_calls': 0,
             'restoration_calls': 0, 'solver_calls': 0, 'ref_actions': 0,
             'publication_helper_main_invocations': 0, 'reporter_invocations': 0,
             'publication_envelope_bind_invocations': 0, 'corrected_caller_validation_invocations': 0,
             'publication_api_new_target_invocations': 0,
             'carrier_roundtrip_decode_invocations': 0, 'recovered': {},
             'accepted_context': None, 'started_unix': time.time()}
    atomic_json(report / 'RECOVERY_INTENT.json', state, exclusive=True)
    atomic_json(report / 'RECOVERY_STATE.json', state)
    archive_path = private / 'original.zip'
    try:
        download_once(archive_path, report, state, {'plan_sha256': plan_sha})
        state['extraction_invocations'] = 1
        state['phase'] = 'EXTRACTION_ENTERED'
        atomic_json(report / 'EXTRACTION_ENTERED.json', state, exclusive=True)
        atomic_json(report / 'RECOVERY_STATE.json', state)
        stage_original_layout(inputs, report)
        with zipfile.ZipFile(archive_path, 'r') as archive:
            members = selected_members(archive, inputs['selected_objects'], report)
            for item, info in members:
                recover_member(archive, item, info, private, report, state)
        need(list(state['recovered']) == [x['module'] for x in inputs['selected_objects']],
             'Recovered exact two-target order mismatch')
        validate_recovered_with_exact_api(inputs, master, caller, state, report, private)
        state['status'] = 'TWO_ORIGINAL_OBJECTS_VERIFIED_PUBLICATION_RECOVERY_ONLY'
        state['phase'] = 'COMPLETE'
        atomic_json(report / 'recovered-objects' / 'manifest.json', {
            'schema': 'p196.original-zip-byte-recovery.v1', 'status': state['status'],
            'original_run': ORIGINAL_RUN, 'original_job': ORIGINAL_JOB, 'original_attempt': 1,
            'original_candidate': ORIGINAL_CANDIDATE, 'original_receipt': ORIGINAL_RECEIPT,
            'original_master': inputs['master'], 'original_caller': inputs['caller'],
            'original_envelope': inputs['envelope'], 'artifact': plan['artifact'],
            'recovery_source_commit': os.environ['GITHUB_SHA'], 'recovery_run_id': int(run_id),
            'recovery_attempt': 1, 'plan_sha256': plan_sha, 'guard_label': GUARD,
            'prior_original_custody': state['prior_original_custody'],
            'recovered': state['recovered'], 'original_publication_exit_code': 1,
            'original_hosted_publication_synthesized': False,
            'publication_original_api': inputs['publication_original_api'],
            'publication_recovery_api': inputs['publication_recovery_api'],
            'publication_control_delta': inputs['publication_control_delta'],
            'compiler_or_replay_invoked': False, 'reporter_invocations': 0,
            'new_mathematical_credit': False, 'carrier_roundtrip_decode_invocations': 0,
            'accepted_context': None}, exclusive=True)
    except BaseException as error:
        state['status'] = 'HOSTED_PUBLICATION_RECOVERY_FAILED_NO_RETRY'
        state['error_type'] = type(error).__name__
        reason = getattr(error, 'reason', None)
        state['sanitized_reason_type'] = type(reason).__name__ if reason is not None else None
        code = getattr(error, 'code', None)
        state['http_status'] = code if type(code) is int else None
        errnum = getattr(reason, 'errno', None)
        state['reason_errno'] = errnum if type(errnum) is int else None
        state['error_detail'] = 'Signed URLs, credentials and response bodies are excluded.'
        raise RuntimeError('Hosted publication recovery failed without retry: ' + state['error_type']) from None
    finally:
        retain_archive(report, archive_path, state)
        state['completed_unix'] = time.time()
        atomic_json(report / 'RECOVERY_STATE.json', state)
        records = [record_file(p, report) for p in sorted(report.rglob('*'))
                   if p.is_file() and p.name != 'REPORT_FILES.json']
        atomic_json(report / 'REPORT_FILES.json', {'files': records,
                    'original_archive_retained_privately': True, 'signed_url_published': False,
                    'separate_archive_retention_artifact_planned': True})
        signal.alarm(0)
        print(json.dumps({'status': state['status'], 'recovered_modules': list(state['recovered']),
                          'archive_download_invocations': state['archive_download_invocations'],
                          'member_open_invocations': state['member_open_invocations'],
                          'publication_api_new_target_invocations': state['publication_api_new_target_invocations'],
                          'proof_calls': 0}), flush=True)

if __name__ == '__main__':
    main()
