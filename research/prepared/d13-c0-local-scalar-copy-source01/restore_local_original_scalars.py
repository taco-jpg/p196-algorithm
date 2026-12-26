#!/usr/bin/env python3
"""Restore two fixed, previously verified local scalar objects without proof calls.

The hosted receipt validator is not imported or changed here. This separate
contract preserves the original leaf module names, local commands and every
original intent/result/log. It does not claim a hosted strict-build receipt.
"""
from pathlib import Path, PurePosixPath
import base64
import hashlib
import json
import os
import re
import stat
import zlib

PLAN_PATH = 'research/prepared/d13-c0-local-scalar-copy-source01/LOCAL_ORIGINAL_COPY_PLAN.json'
PLAN_SHA256 = 'ce861bad3e52c198883716a4b3203d8483c0ab5cdfb8b97865979b6b1b838281'
PLAN_BLOB = '7ac66e371cd2dde8c27dc05187531b92b4d07a4c'
PLAN_BYTES = 114873
TEXT_LIMIT = 8 * 1024**2
OBJECT_LIMIT = 32 * 1024**2
MODULE_ORDER = ['Query22C0HighPairScalar', 'Query22C0HighPairEleventhScalar']
AXIOM_ALLOWLIST = {'propext', 'Classical.choice', 'Quot.sound'}
ACTION_ORDER = ['build', 'replay', 'imported_audit']
PROOF_LIMITS = {
    'address_space_bytes': 8 * 1024**3,
    'cpu_seconds': 1200, 'wall_seconds': 1210, 'threads': 1,
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob_id(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode('ascii') + b'\0' + data).hexdigest()


def pair(pin):
    return {'sha256': pin['sha256'], 'bytes': pin['bytes']}


def safe(name):
    path = PurePosixPath(name)
    assert isinstance(name, str) and name and '\\' not in name
    assert not path.is_absolute() and '..' not in path.parts
    assert path.as_posix() == name and all(p not in ('', '.') for p in path.parts)
    return path


def no_symlink_path(root, name):
    assert root.is_absolute() and root.is_dir() and not root.is_symlink()
    path = root
    for part in safe(name).parts:
        path = path / part
        assert not path.is_symlink()
    return path


def snapshot(path):
    value = path.stat()
    assert stat.S_ISREG(value.st_mode)
    return (value.st_dev, value.st_ino, value.st_mode, value.st_size,
            value.st_mtime_ns, value.st_ctime_ns)


def exclusive(root, name, data):
    assert isinstance(data, bytes) and len(data) <= OBJECT_LIMIT
    path = no_symlink_path(root, name)
    path.parent.mkdir(parents=True, exist_ok=True)
    assert not path.exists() and not path.is_symlink()
    with path.open('xb') as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(0o444)
    return path


def json_record(root, name, value):
    raw = (json.dumps(value, indent=2, ensure_ascii=True) + '\n').encode('utf-8')
    assert len(raw) <= TEXT_LIMIT
    return exclusive(root, name, raw)


def imports(raw):
    return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$', raw.decode('utf-8'), re.M)


def selectors(raw):
    return re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',
                      raw.decode('utf-8'), re.M)


def original_axioms(raw, endpoints):
    text = raw.decode('utf-8')
    result = {}
    pattern = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")
    def keep(match):
        name = match.group(1)
        assert name not in result
        axioms = [part.strip() for part in match.group(2).split(',') if part.strip()]
        assert len(set(axioms)) == len(axioms) and set(axioms) <= AXIOM_ALLOWLIST
        result[name] = axioms
        return ''
    residue = pattern.sub(keep, text)
    assert not residue.strip() and list(result) == endpoints
    return result


def validate_original(entry, read_bound):
    """Validate only saved metadata and source text; never decode a carrier."""
    module = entry['module']
    manifest = json.loads(read_bound(entry['manifest']))
    assert manifest == entry['expected_manifest']
    assert manifest['module'] == module and manifest['namespace'] == entry['namespace']
    assert manifest['status'] == entry['manifest_status']
    assert manifest['endpoints'] == entry['endpoints']
    assert manifest['limits'] == PROOF_LIMITS
    assert pair(manifest['source']) == pair(entry['source'])
    assert manifest['source']['blob'] == entry['source']['blob']
    assert manifest['object'] == entry['object']
    assert pair(manifest['carrier']) == pair(entry['carrier'])
    assert manifest['carrier']['blob'] == entry['carrier']['blob']
    assert manifest['carrier'].get('gzip') == entry['gzip']
    rows = manifest.get('rows', manifest.get('files'))
    assert len(rows) == (12 if entry['tag'] == 'scalar6' else 17)
    original = [{key: row[key] for key in ('path', 'blob', 'sha256', 'bytes')}
                for row in rows]
    planned = [{'path': row['original_path'], 'blob': row['blob'],
                'sha256': row['sha256'], 'bytes': row['bytes']}
               for row in entry['original_files']]
    assert original == planned
    assert sum(row['blob'] == entry['carrier']['blob']
               for row in entry['original_files']) == 1
    for row in entry['original_files']:
        if row['path'] != entry['carrier']['path']:
            read_bound(row)
    source = read_bound(entry['source'])
    audit = read_bound(entry['audit_source'])
    assert imports(source) == entry['imports'] == ['Lean']
    assert selectors(source) == entry['endpoints']
    assert imports(audit) == [module] and selectors(audit) == entry['endpoints']
    results = []
    for action in ACTION_ORDER:
        record = entry['actions'][action]
        intent = json.loads(read_bound(record['intent']))
        result = json.loads(read_bound(record['result']))
        log = read_bound(record['log'])
        assert intent == record['expected_intent']
        assert result == record['expected_result']
        assert intent['status'] == 'ORIGINAL_CALL_ENTERED'
        assert result['status'] == 'RETURNED'
        assert intent['original_calls'] == result['original_calls'] == 1
        assert result['exit_code'] == 0
        assert intent['limits'] == result['limits'] == PROOF_LIMITS
        for key, value in intent.items():
            if key != 'status':
                assert result[key] == value
        assert intent['command'] == result['command'] == record['expected_command']
        assert result['log'] == pair(record['log'])
        assert result[record['object_result_field']] == entry['object']
        if action != 'build':
            assert intent['object_before'] == entry['object']
            assert intent['cwd'] == intent['LEAN_PATH'] == entry['original_directory']
        if action == 'replay':
            assert log == b''
        else:
            assert original_axioms(log, entry['endpoints']) == entry['axioms']
        results.append(result)
    if entry['tag'] == 'scalar6':
        assert manifest['original_calls'] == {
            'build': 1, 'replay': 1, 'imported_audit': 1}
        assert manifest['seconds'] == {
            'build': results[0]['seconds'], 'replay': results[1]['seconds'],
            'audit': results[2]['seconds']}
        assert entry['axioms'][entry['namespace'] + '.high_six'] == ['propext', 'Quot.sound']
    else:
        assert manifest['original_actions'] == {
            'build': 1, 'official_same_object_replay': 1, 'imported_endpoint_audit': 1}
        selected = [{key: result[key] for key in
                     ('command', 'exit_code', 'seconds', 'object', 'log')}
                    for result in results]
        assert manifest['outcomes'] == selected
        verification = json.loads(read_bound(entry['extra_records']['verification']))
        assert verification == {
            'status': 'PASS_STRICT_REPLAY_IMPORTED_AUDIT',
            'module': module, 'source': pair(entry['source']),
            'object': entry['object'], 'results': results}
        carrier_record = json.loads(read_bound(entry['extra_records']['object_carrier']))
        assert carrier_record == {
            'module': module, 'object': entry['object'], 'gzip': entry['gzip'],
            'carrier': pair(entry['carrier']), 'compression_calls': 1}
    provenance = entry['module_record']['provenance']
    assert provenance['hosted_run'] is None and provenance['hosted_job'] is None
    assert provenance['hosted_receipt'] is None
    assert provenance['original_warning_as_error_flag_recorded'] is False
    assert provenance['original_commands_preserved'] is True
    assert provenance['axioms'] == entry['axioms']
    return {'module': module, 'manifest': entry['manifest'],
            'source': pair(entry['source']), 'object': entry['object'],
            'original_results': results, 'axioms': entry['axioms'],
            'original_proof_calls_repeated': 0, 'original_provider_reads': 0}


def restore_local_original_scalars(c, repo, payload, out):
    """Called once by a separately bound outer restorer after hosted restoration.

    All original metadata validates before either saved carrier is read.
    The returned closure authenticates staged pairs and checks that every
    previously read input keeps the same inode/size/mode/timestamps. It never
    rereads a carrier. Existing hosted source/object files are not overwritten.
    """
    if not __debug__:
        raise RuntimeError('optimized Python is not an accepted execution mode')
    repo, payload, out = Path(repo).absolute(), Path(payload).absolute(), Path(out).absolute()
    for root in (repo, payload, out):
        assert root.is_dir() and not root.is_symlink()
    binding = c['local_original_scalar_copy']
    plan_pin = {'path': PLAN_PATH, 'blob': PLAN_BLOB,
                'sha256': PLAN_SHA256, 'bytes': PLAN_BYTES}
    assert binding['plan'] == plan_pin and binding['module_order'] == MODULE_ORDER
    assert set(binding) == {'plan', 'helper', 'module_order'}
    cache, watched = {}, {}
    def read_bound(pin):
        path = no_symlink_path(repo, pin['path'])
        assert c['public_files'][pin['path']] == pair(pin)
        assert type(pin['bytes']) is int and 0 <= pin['bytes'] <= TEXT_LIMIT
        if pin['path'] in cache:
            raw, previous_pin = cache[pin['path']]
            assert previous_pin == {key: pin[key] for key in ('path', 'blob', 'sha256', 'bytes')}
            assert snapshot(path) == watched[path]
            return raw
        before = snapshot(path)
        assert before[3] == pin['bytes']
        with path.open('rb') as stream:
            raw = stream.read(TEXT_LIMIT + 1)
        assert len(raw) == pin['bytes'] and digest(raw) == pin['sha256']
        assert blob_id(raw) == pin['blob'] and snapshot(path) == before
        watched[path] = before
        cache[pin['path']] = (raw, {key: pin[key] for key in ('path', 'blob', 'sha256', 'bytes')})
        return raw
    helper_path = no_symlink_path(repo, binding['helper']['path'])
    assert helper_path.resolve() == Path(__file__).resolve()
    read_bound(binding['helper'])
    plan = json.loads(read_bound(plan_pin))
    assert plan['schema'] == 'p196-fixed-original-local-scalar-copy-plan-v1'
    assert plan['module_order'] == MODULE_ORDER
    assert [entry['module'] for entry in plan['entries']] == MODULE_ORDER
    assert len(plan['entries']) == 2 and len(plan['original_files']) == 31
    assert plan['text_limit_bytes'] == TEXT_LIMIT and plan['object_limit_bytes'] == OBJECT_LIMIT
    assert plan['original_proof_limits'] == PROOF_LIMITS
    assert plan['future_copy_budget'] == {
        'saved_carrier_reads_per_module': 1, 'saved_carrier_decodes_per_module': 1,
        'original_provider_reads': 0, 'proof_calls': 0}
    assert plan['future_hosted_context'] is None and plan['future_hosted_dependency_count'] is None
    assert plan['future_caller'] is None and plan['future_candidate'] is None
    assert plan['cloud_validator'] == {
        'bytes': 8534,
        'sha256': '17b8dc470d73248c55e3579042a52dfea86badd773104e0cf2d48cd3bfa4d681',
        'policy': 'PRESERVE_BYTE_EXACT_SEPARATE_VALIDATOR'}
    assert c['expected_compiler_sha256'] == plan['compiler']['sha256']
    assert c['expected_checker_sha256'] == plan['checker']['sha256']
    assert c['checker_source_commit'] == plan['checker']['commit']
    assert c['dependency_compilation_permitted'] is False
    assert c['dependency_replay_repeated'] is False
    validated = []
    destinations = []
    for entry in plan['entries']:
        module, row = entry['module'], entry['module_record']
        assert module not in c['target_order']
        assert c['modules'][module] == row
        assert row['source'] == 'sources/' + module + '.lean'
        assert row['object'] == 'lib/' + module + '.olean'
        assert row['new_compilation'] is False and row['imports'] == ['Lean']
        for kind in ('source', 'object'):
            pin = {'sha256': row[kind + '_sha256'], 'bytes': row[kind + '_bytes']}
            assert c['files'][row[kind]] == pin
            path = no_symlink_path(payload, row[kind])
            assert not path.exists()
            destinations.append((path, pin))
        validated.append(validate_original(entry, read_bound))
    carrier_names = {entry['carrier']['path'] for entry in plan['entries']}
    assert not carrier_names.intersection(cache)
    journal = out / 'original-local-scalars'
    assert not journal.exists() and not journal.is_symlink()
    journal.mkdir()
    json_record(journal, 'COPY_INTENT.json', {
        'status': 'COPY_ONLY_ENTERED', 'plan': plan_pin,
        'module_order': MODULE_ORDER, 'metadata_validated': validated,
        'saved_carrier_read_budget_each': 1, 'saved_carrier_decode_budget_each': 1,
        'new_proof_calls': 0, 'original_provider_reads': 0})
    completed = []
    try:
        for entry in plan['entries']:
            module = entry['module']
            json_record(journal, module + '.COPY_ENTERED.json', {
                'status': 'COPY_ENTERED_ONCE', 'module': module,
                'carrier': entry['carrier'], 'expected_object': entry['object'],
                'saved_carrier_read_invocations': 1, 'saved_carrier_decode_invocations': 1,
                'proof_calls': 0, 'original_provider_reads': 0})
            encoded = read_bound(entry['carrier'])
            compact = re.sub(rb'[ \t\r\n]', b'', encoded)
            compressed = base64.b64decode(compact, validate=True)
            assert len(compressed) <= TEXT_LIMIT
            if entry['gzip'] is not None:
                assert len(compressed) == entry['gzip']['bytes']
                assert digest(compressed) == entry['gzip']['sha256']
            size = entry['object']['bytes']
            assert type(size) is int and 0 < size <= OBJECT_LIMIT
            decoder = zlib.decompressobj(16 + zlib.MAX_WBITS)
            obj = decoder.decompress(compressed, size + 1)
            assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
            assert len(obj) == size and digest(obj) == entry['object']['sha256']
            row = entry['module_record']
            source = read_bound(entry['source'])
            exclusive(payload, row['source'], source)
            exclusive(payload, row['object'], obj)
            result = {
                'status': 'EXACT_SAVED_LOCAL_PAIR_COPIED', 'module': module,
                'source': pair(entry['source']), 'object': entry['object'],
                'original_manifest': entry['manifest'], 'axioms': entry['axioms'],
                'saved_carrier_reads': 1, 'saved_carrier_decodes': 1,
                'original_provider_reads': 0, 'proof_calls': 0,
                'hosted_receipt_invented': False}
            json_record(journal, module + '.COPIED.json', result)
            completed.append(result)
        def unchanged():
            for path, before in watched.items():
                assert not path.is_symlink() and snapshot(path) == before
            for path, pin in destinations:
                assert path.is_file() and not path.is_symlink()
                assert path.stat().st_size == pin['bytes']
                with path.open('rb') as stream:
                    data = stream.read(OBJECT_LIMIT + 1)
                assert len(data) == pin['bytes'] and digest(data) == pin['sha256']
        unchanged()
        receipt = {
            'status': 'TWO_ORIGINAL_LOCAL_SCALAR_PAIRS_COPIED_NO_PROOF_CALLS',
            'plan': plan_pin, 'modules': completed,
            'original_provenance': validated, 'input_paths_checked': len(watched),
            'input_integrity': 'Exact hashes before use; inode/size/mode/mtime/ctime retained after use.',
            'staged_pairs_rehashed': True, 'cloud_validator_modified': False,
            'saved_carriers_reread_by_integrity_closure': False,
            'original_provider_reads': 0, 'proof_calls': 0}
        json_record(journal, 'COPY_RECEIPT.json', receipt)
        return receipt, unchanged
    except BaseException as error:
        json_record(journal, 'COPY_FAILURE.json', {
            'status': 'COPY_FAILED_NO_RETRY', 'exception_type': type(error).__name__,
            'message': str(error)[:2048], 'completed_modules': [row['module'] for row in completed],
            'original_provider_reads': 0, 'proof_calls': 0})
        raise
