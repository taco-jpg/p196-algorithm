#!/usr/bin/env python3
"""Recover one original accepted NineInterval object by exact bounded copy only."""
from pathlib import Path, PurePosixPath
import base64, gzip, hashlib, io, json, os, re, signal, stat, sys, time, urllib.error, urllib.parse, urllib.request, zipfile

REPO = Path.cwd().resolve()
DIR = REPO / 'research/ci/d13_nine_interval_object_copy'
MODULE = 'P196.UniformSixRelaxationProbe.EvenNineIntervalTurn'
BRANCH = 'research/d13-nine-interval-object-copy-ci'
OUTPUT = 'd13-nine-interval-original-copy-copy'
MAX_OBJECT = 32 * 1024**2
MAX_RECORD = 2 * 1024**2
MAX_MEMBERS = 100000

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def safe(name):
    p = PurePosixPath(name)
    assert name and '\\' not in name and not p.is_absolute() and '..' not in p.parts
    assert p.as_posix() == name
    return p

def write_new(root, name, raw):
    p = root.joinpath(*safe(name).parts)
    p.parent.mkdir(parents=True, exist_ok=True)
    assert not p.exists() and not p.is_symlink()
    with p.open('xb') as f:
        f.write(raw)
    p.chmod(0o444)
    return p

def atomic(path, value):
    raw = (json.dumps(value, indent=2) + '\n').encode()
    tmp = path.with_name(path.name + '.tmp')
    assert not tmp.exists() and not tmp.is_symlink()
    tmp.write_bytes(raw)
    tmp.replace(path)

def printed_axioms(raw):
    text = raw.decode('utf-8')
    assert 'sorryAx' not in text
    found = {}
    for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        assert name not in found
        found[name] = [x.strip() for x in values.split(',') if x.strip()]
    return found

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def request_json(url, token):
    req = urllib.request.Request(url, headers={
        'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
        'X-GitHub-Api-Version': '2022-11-28', 'User-Agent': 'p196-copy-only-custody'})
    with urllib.request.urlopen(req, timeout=60) as response:
        raw = response.read(MAX_RECORD + 1)
    assert len(raw) <= MAX_RECORD
    return json.loads(raw), raw

def download_original(c, out, token):
    spec = c['artifact']
    api = 'https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/' + str(spec['id'])
    meta, meta_raw = request_json(api, token)
    assert meta['id'] == spec['id'] and meta['name'] == spec['name']
    assert meta['size_in_bytes'] == spec['bytes'] and meta['expired'] is False
    assert meta['digest'] == 'sha256:' + spec['sha256']
    assert meta['workflow_run']['id'] == c['original_run']
    assert meta['workflow_run']['head_sha'] == c['original_source_commit']
    assert meta['archive_download_url'] == api + '/zip'
    write_new(out, 'artifact-metadata.json', meta_raw)
    archive = out / 'original-artifact.zip'
    part = out / 'original-artifact.zip.part'
    attempts = []
    for attempt in range(1, 4):
        assert not archive.exists() and not part.exists()
        request = urllib.request.Request(api + '/zip', headers={
            'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
            'X-GitHub-Api-Version': '2022-11-28', 'User-Agent': 'p196-copy-only-custody'})
        try:
            try:
                response = urllib.request.build_opener(NoRedirect()).open(request, timeout=60)
            except urllib.error.HTTPError as redirect:
                if redirect.code not in (301, 302, 303, 307, 308):
                    raise
                location = redirect.headers.get('Location', '')
                parsed = urllib.parse.urlparse(location)
                assert parsed.scheme == 'https' and not parsed.username and not parsed.password
                host = (parsed.hostname or '').lower()
                assert host.endswith('.blob.core.windows.net') or host.endswith('.githubusercontent.com') or host.endswith('.amazonaws.com')
                # Signed storage request deliberately has no GitHub Authorization header.
                response = urllib.request.urlopen(urllib.request.Request(location), timeout=60)
            with response, part.open('xb') as f:
                count = 0
                while True:
                    chunk = response.read(1024 * 1024)
                    if not chunk:
                        break
                    count += len(chunk)
                    assert count <= spec['bytes']
                    f.write(chunk)
            assert count == spec['bytes']
            assert digest(part.read_bytes()) == spec['sha256']
            part.replace(archive)
            attempts.append({'attempt': attempt, 'status': 'EXACT_ZIP_DOWNLOADED', 'bytes': count})
            atomic(out / 'download-attempts.json', attempts)
            return archive
        except (urllib.error.URLError, TimeoutError, ConnectionError, OSError) as error:
            if part.exists():
                part.unlink()
            attempts.append({'attempt': attempt, 'status': 'TRANSPORT_ERROR', 'error_type': type(error).__name__})
            atomic(out / 'download-attempts.json', attempts)
            if attempt == 3:
                raise
            time.sleep(2)
    raise RuntimeError('bounded artifact download did not return')

def main():
    assert os.environ['GITHUB_REF_NAME'] == BRANCH
    assert os.environ['GITHUB_RUN_ATTEMPT'] == '1'
    out = Path(os.environ['RUNNER_TEMP']) / OUTPUT
    assert not out.exists() and not out.is_symlink()
    out.mkdir()
    guard = {'status': 'COPY_BODY_ENTERED', 'invocations': 1,
             'recovery_source_commit': os.environ['GITHUB_SHA'],
             'original_run': 51590391089, 'proof_calls': 0, 'query_calls': 0}
    atomic(out / 'COPY_GUARD.json', guard)
    result = {'status': 'RUNNING', 'compiler_calls': 0, 'checker_calls': 0,
              'old_proof_repeated': False, 'query_calls': 0}
    try:
        pinfile = DIR / 'RECOVERY_PINS.json'
        pins_raw = pinfile.read_bytes()
        assert digest(pins_raw) == sys.argv[1] == os.environ['PINS_SHA256']
        c = json.loads(pins_raw)
        assert c['module'] == MODULE and c['branch'] == BRANCH
        assert c['proof_execution_permitted'] is False
        watched = {}
        def public(pin):
            p = REPO.joinpath(*safe(pin['path']).parts)
            assert p.is_file() and not p.is_symlink()
            raw = p.read_bytes()
            assert len(raw) == pin['bytes'] and digest(raw) == pin['sha256']
            watched[p] = (pin['sha256'], pin['bytes'])
            return raw
        for name, pin in c['public_files'].items():
            public({'path': name, **pin})
        assert digest(Path(__file__).read_bytes()) == c['recovery_script']['sha256']
        original = {name: public(pin) for name, pin in c['original_records'].items()}
        master = json.loads(original['strict-object-verification.json'])
        target = json.loads(original['target-0.json'])
        oldpins = json.loads(original['source_pins.json'])
        receipt = json.loads(original['receipt_manifest.json'])
        context = json.loads(public(c['selected_context']))
        source_expected = public(c['original_source'])
        assert master['status'] == receipt['status'] == 'passed'
        assert master['source_commit'] == receipt['source_commit'] == c['original_source_commit']
        assert int(receipt['run_id']) == c['original_run'] and int(receipt['run_attempt']) == 1
        assert master['completed_targets'] == receipt['completed_targets'] == [MODULE]
        assert master['targets'] == {MODULE: target}
        assert master['actions'] == [target['build'], target['replay'], target['endpoint_audit']]
        assert target['status'] == 'passed' and target['stage'] == 'complete'
        assert target['module'] == MODULE and target['completed_predecessors'] == []
        assert target['predecessor_objects'] == {}
        assert target['endpoints'] == c['endpoints']
        assert target['axioms'] == target['build_axioms'] == c['axioms']
        assert set(target['axioms']) == set(c['endpoints'])
        assert all(set(v) <= {'propext', 'Quot.sound'} for v in target['axioms'].values())
        assert digest(original['source_pins.json']) == master['manifest_sha256']
        for name, sha in receipt['sha256'].items():
            assert name in original and digest(original[name]) == sha
        for flag in ('source_unchanged', 'object_unchanged', 'object_unchanged_after_replay',
                     'strict_object_and_replayed_object_identical'):
            assert target[flag] is True
        assert master['all_input_bytes_unchanged'] is True
        assert master['strict_objects_and_replayed_objects_identical'] is True
        assert master['dependency_compilation'] is False
        assert master['dependency_replays_repeated'] is False and master['old_receipts_rebound'] is False
        for key in ('compiler_sha256', 'checker_sha256', 'checker_commit'):
            assert master[key] == c['runtime'][key] == context['runtime'][key]
        assert len(master['modules']) == 130
        for name, row in master['modules'].items():
            retained = context['modules'][name]
            for key in ('source_sha256', 'object_sha256', 'imports'):
                assert row[key] == retained[key]
        binding = oldpins['targets'][MODULE]
        assert binding['imports'] == c['imports']
        assert target['source_sha256'] == binding['source_sha256'] == c['original_source']['sha256']
        assert target['object_sha256'] == c['object_sha256']
        oldout = c['original_output']
        assert target['source'] == oldout + '/' + c['source_member']
        assert target['object'] == oldout + '/' + c['object_member']
        commands = {
            'build': [master['compiler'], '-j1', '-DwarningAsError=true', '-o', target['object'], target['source']],
            'replay': [master['checker'], MODULE],
            'endpoint_audit': [master['compiler'], '-j1', '-DwarningAsError=true', oldout + '/AuditTarget0.lean']}
        for key, command in commands.items():
            action = target[key]
            assert action['command'] == command and action['exit_code'] == 0
            assert action['status'] == 'passed' and action['wall_timeout'] is False
            assert action['cwd'] == oldout + '/payload/sources'
            assert action['LEAN_PATH'] == oldout + '/payload/lib' and action['LEAN_NUM_THREADS'] == '1'
            assert action['cpu_limit_seconds'] == 1200 and action['wall_limit_seconds'] == 1210
            assert action['address_space_limit_bytes'] == 8589934592
        token = os.environ['GH_TOKEN']
        archive = download_original(c, out, token)
        selected = {}
        with zipfile.ZipFile(archive) as z:
            entries = z.infolist()
            assert len(entries) <= MAX_MEMBERS
            def member(name, sha, size=None, limit=MAX_RECORD):
                safe(name)
                found = [x for x in entries if x.filename == name]
                assert len(found) == 1
                info = found[0]
                assert not info.is_dir() and not (info.flag_bits & 1)
                mode = (info.external_attr >> 16) & 0xffff
                assert not stat.S_ISLNK(mode)
                assert 0 <= info.file_size <= limit
                assert size is None or info.file_size == size
                with z.open(info, 'r') as f:
                    raw = f.read(limit + 1)
                assert len(raw) == info.file_size <= limit and digest(raw) == sha
                selected[name] = {'sha256': sha, 'bytes': len(raw)}
                return raw
            for name, expected in original.items():
                if name == 'receipt_manifest.json':
                    continue
                assert member(name, digest(expected), len(expected)) == expected
            source = member(c['source_member'], c['original_source']['sha256'], c['original_source']['bytes'])
            assert source == source_expected
            logs = {}
            for key in ('build', 'replay', 'endpoint_audit'):
                action = target[key]
                filename = action['name'] + '.log'
                assert action['log'] == oldout + '/' + filename
                logs[filename] = member(filename, action['log_sha256'])
                if key in ('build', 'endpoint_audit'):
                    assert printed_axioms(logs[filename]) == target['axioms']
            audit = member('AuditTarget0.lean', target['audit_source_sha256'])
            assert re.findall(r'^import\s+(\S+)$', audit.decode(), re.M) == [MODULE]
            assert re.findall(r'^#print axioms\s+(\S+)$', audit.decode(), re.M) == c['endpoints']
            optional_actions = {}
            for key in ('build', 'replay', 'endpoint_audit'):
                name = target[key]['name'] + '.json'
                found = [x for x in entries if x.filename == name]
                if found:
                    assert len(found) == 1 and not found[0].is_dir()
                    info = found[0]
                    assert info.file_size <= MAX_RECORD and not stat.S_ISLNK((info.external_attr >> 16) & 0xffff)
                    with z.open(info, 'r') as f:
                        raw = f.read(MAX_RECORD + 1)
                    assert len(raw) == info.file_size <= MAX_RECORD
                    assert json.loads(raw) == target[key]
                    optional_actions[name] = raw
                    selected[name] = {'sha256': digest(raw), 'bytes': len(raw)}
            # The selected original object is read exactly once; no imported environment is opened.
            obj = member(c['object_member'], c['object_sha256'], limit=MAX_OBJECT)
        assert len(obj) > 0
        portable = out / 'portable'
        portable.mkdir()
        for name, raw in original.items():
            write_new(portable, 'original/' + name, raw)
        for name, raw in logs.items():
            write_new(portable, 'original/' + name, raw)
        for name, raw in optional_actions.items():
            write_new(portable, 'original/' + name, raw)
        write_new(portable, 'original/AuditTarget0.lean', audit)
        source_file = 'objects/' + MODULE + '.lean'
        object_file = 'objects/' + MODULE + '.olean.gz.b64'
        compressed = gzip.compress(obj, compresslevel=9, mtime=0)
        encoded = base64.encodebytes(compressed)
        write_new(portable, source_file, source)
        write_new(portable, object_file, encoded)
        for p, (sha, size) in watched.items():
            assert p.is_file() and not p.is_symlink() and p.stat().st_size == size and digest(p.read_bytes()) == sha
        pair = {
            'module': MODULE, 'source_file': source_file, 'source_sha256': digest(source), 'source_bytes': len(source),
            'encoded_object_file': object_file, 'encoding': 'gzip-mtime0-base64-lines',
            'base64_sha256': digest(encoded), 'base64_bytes': len(encoded),
            'gzip_sha256': digest(compressed), 'gzip_bytes': len(compressed),
            'object_sha256': digest(obj), 'object_bytes': len(obj),
            'original_source_commit': c['original_source_commit'], 'original_receipt_commit': c['original_receipt_commit'],
            'original_run': c['original_run'], 'original_target_selector': ['targets', MODULE],
            'original_master_sha256': digest(original['strict-object-verification.json']),
            'original_target_sha256': digest(original['target-0.json']), 'original_master_status': 'passed',
            'original_artifact': c['artifact'], 'original_axioms': target['axioms'],
            'original_imports': c['imports'], 'runtime': c['runtime'],
            'archive_object_extractions': 1, 'old_object_recompilations': 0, 'old_object_replays': 0,
            'new_proof_acceptance_claim': False}
        write_new(portable, 'objects/' + MODULE + '.json', (json.dumps(pair, indent=2) + '\n').encode())
        result.update(status='ORIGINAL_ACCEPTED_PAIR_EXACT_COPY_COMPLETE', original_source_commit=c['original_source_commit'],
                      original_receipt_commit=c['original_receipt_commit'], original_run=c['original_run'],
                      artifact=c['artifact'], selected_archive_members=selected, pair=pair,
                      original130_import_pairs_match_selected_context=True, original_receipts_preserved=True,
                      selected_context=c['selected_context'], original_object_bytes_first_observed=len(obj),
                      original_object_extractions=1, new_object_compilations=0, archive_scope='Only exact selected members read')
        manifest = {'status': result['status'], 'proof_execution': False, 'recovery_source_commit': os.environ['GITHUB_SHA'],
                    'original_source_commit': c['original_source_commit'], 'original_receipt_commit': c['original_receipt_commit'],
                    'pair': pair, 'files': {p.relative_to(portable).as_posix(): {'sha256': digest(p.read_bytes()), 'bytes': p.stat().st_size}
                                          for p in portable.rglob('*') if p.is_file()}}
        write_new(portable, 'manifest.json', (json.dumps(manifest, indent=2) + '\n').encode())
        guard['status'] = 'RETURNED_COPY_SUCCESS'
    except BaseException as error:
        result.update(status='COPY_RECOVERY_FAILED_NO_NEW_PROOF', error_type=type(error).__name__,
                      detail=str(error).split('?')[0][:500])
        guard['status'] = 'RETURNED_COPY_FAILURE'
        raise
    finally:
        atomic(out / 'RECOVERY.json', result)
        atomic(out / 'COPY_GUARD.json', guard)

if __name__ == '__main__':
    signal.alarm(600)
    main()
