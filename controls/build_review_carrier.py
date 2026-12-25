#!/usr/bin/env python3
"""Build bounded complete review input from an actually restored source960 workspace.

Read-only with respect to every input and the canonical checkout. No acquisition,
preparer, coordinator, transaction, Git command, native gate or test is invoked.
The carrier is review input, never component/native/main acceptance.
"""
from __future__ import annotations
import argparse
import base64
import datetime as dt
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import stat
import sys
import time
import traceback

R = Path('/workspace/library-files/.p196-review104')
TARGET = R / 'final_union'
EXTERNAL = Path('/workspace/library-files/.p196-continuation104')
SELF = EXTERNAL / 'continuation_preparation_01/controls/build_review_carrier.py'
OUT = EXTERNAL / 'review_carrier'
PREPARATION = R / 'continuation_preparation_01/source_preparation'
MATERIALIZATION = R / 'continuation_preparation_01/materialization/materialization-receipt.json'
RESTORATION = EXTERNAL / 'restoration/restoration-receipt.json'
BINDING = EXTERNAL / 'workspace_restoration_bindings/binding-receipt.json'
INTAKE = EXTERNAL / 'intake'
OP6 = R / 'operational_custody6_preparation'
OP6_COMPONENT = OP6 / 'component'
OP6_CALLER = OP6 / 'caller'
CAPTURE = R / 'native_custody_navigation_new_capture_01/captured'
BUILDER_PORT = R / 'native_custody_navigation_new_capture_01/builder_port'
DOC_WORK = R / 'current_navigation_snapshot_clarification_component_01'
REPORT_COMPONENT = R / 'report170_component_preparation/component'
COLLECTION_ROOTS = [CAPTURE, BUILDER_PORT, DOC_WORK / 'packet', DOC_WORK / 'control', REPORT_COMPONENT]
TREE = '89f8e643cce4ff8a71b8b151a4cd8b390686ca9b'
HEAD = 'f1456b7c541ac609c61e2124121ae82f9aeb8712'
SPEC = 'f2fe5139d5f2e2919a6edb922c9fd10a1f9dfb6d'
MAP = 'docs/history/physical_migration.json'
MAP_PIN = {'bytes': 56438118, 'sha256': '51408907cfdc47fe6f87fc357d72425f7bf26fda6c07e4d489dbf78c6f14f5f2', 'git_blob': '68520373f2a5ef34561654eb4d65b8aec4a71b91'}
COORDINATOR_PIN = {'bytes': 44235, 'sha256': '29b728dbdd9e88f9730ca5e6cb7c6948a7a239ca547f340d646ddcecaa63fc78', 'git_blob': '5500a31441cd270b7c30e38e78889969f7022da1'}
SOURCE_RECEIPT_PIN = {'bytes': 12233, 'sha256': '49ac02b7f546a4f82aae035866b61a85f74050fbcd3cc8d44aa43ccad12f4180', 'git_blob': '8b62922d9a81b5ec9c928894c126758e04ada78a'}
COLLECTION_PIN = {'bytes': 191649, 'sha256': '2cb47c200b43c6bb807e8f4e149ba64999e8977dbbb978ccdd93dbfc5ef272ed', 'git_blob': 'db94310581583e70bfc0818e93282aaae385b727'}
MATERIALIZATION_PIN = {'bytes': 17040, 'sha256': '3778bcd8e8376bbc0038667a2e0b2aa56d5fdca06b99d7d0eb4bd6e00bee7ee1', 'git_blob': '7ceaab3332aa72d4bb23d6563490df031977bccb'}
RESTORER_PIN = {'bytes': 52276, 'sha256': '9a579971849a1c3caf58fe8e85ad86de7cdbff857bb90e53ffc1ff6b7d5ab490', 'git_blob': '4dead009193c3f52f6e4dd1b7c9ef10ef17eeae3'}
BINDER_PIN = {'bytes': 28239, 'sha256': 'a14490996bf655602f9c81a987377cb1c0d056bc3773bee7504ff2be93961781', 'git_blob': '79673b87cb5a37eabdbbf5454d58cde89f7978cd'}
INTAKE_PIN = {'bytes': 20551, 'sha256': '60a1df0a2f542c91ad166cd888e2ff519cb384aadcc2266bc04ec478be230406', 'git_blob': '68022c69bb8725706e5d39816c90d58f84097dc7'}
OP6_CALLER_PIN = {'bytes': 38051, 'sha256': '8bbc5226f3aa7df570fb49162e976dee37b1c9a1e8a451c816d1d317f35d0d0b', 'git_blob': 'f1e059e5c40bd0c3fe2d881156e348d7d83a8172'}
OP6_PREPARER_PIN = {'bytes': 18443, 'sha256': '84eaa32be8e989e7604ebbf566d75c28e217e5af0780a294542f57b9bd2fb858', 'git_blob': 'efa8fe013e265900181d666bd5d9c570cdcfe496'}
NATIVE_PIN = {'bytes': 3378716, 'sha256': 'eba7471764c0486024d78e75c852906b095f59526d7a9a111625e403ae9129fd', 'git_blob': '010e1675c005b978821313fbdc0481ebec825fc4'}
NATIVE_IDENTITY = '735ac8fe477be29aee2446a8998f81cd6dd1cf9382338073c643222be29db3e5'
SOURCE_CONTROLLER = '960bf3fbbc1b4ffe29eeb256422981fbd782e0ad'
SOURCE_OBSERVATION = {'git_blob': '43472db89afb15d180648c7cb00a7fcd25d37986', 'bytes': 177327, 'sha256': '8765ace26907eca75af8ebebdbcc71c90abffa3698ec1aacec7d9a97944ddc24'}
ORIGINAL_OUTER_ZIP = {'bytes': 1335380336, 'sha256': 'a2b96353f9d362281e6a33d87e93872ba47f427416b52501b4c43ca392e9b6cf'}
ORIGINAL_INNER_ARCHIVE = {'bytes': 1325554574, 'sha256': '996d420c21b2ed7fb1a40fb39ddbf55ba066e4f6c85a2fdc6eccedcc8ac0a65a', 'git_blob': '82616cbc0b76744027914698e24e74bcc31596d2'}
WORK_SECONDS = 570
CLEANUP_SECONDS = 20
MAX_METADATA = 32 * 1024**2
MAX_EMBEDDED_FILE = 16 * 1024**2
MAX_EMBEDDED_BYTES = 96 * 1024**2
MAX_CARRIER_BYTES = 160 * 1024**2
MAX_STDOUT_BYTES = 6 * 1024**2
MAX_TREE_FILES = 10000
MAX_COLLECTION_BYTES = 2 * 1024**3
FRAME_CHARS = 16384
FRAME_PREFIX = 'P196_REVIEW_CARRIER_V1'
HEX40 = re.compile(r'[0-9a-f]{40}\Z')
HEX64 = re.compile(r'[0-9a-f]{64}\Z')
WATCHED = {}
REFERENCED_LARGE = {}
TREES = {}
RECORDS = {}
BODIES = {}
CUSTODY = []
TOTAL_BODY_BYTES = 0
OWNED_OUTPUT = None
OUTPUT_SEQUENCE = 0
STARTED = None
CANONICAL_BEFORE = None

def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def identity(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


def stamp(info):
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns,
            info.st_ctime_ns, stat.S_IMODE(info.st_mode))


def read(path, mode=None):
    need(path.is_absolute() and path.resolve(strict=True) == path, 'Redirected input: ' + str(path))
    fd = os.open(path, os.O_RDONLY | getattr(os, 'O_NOFOLLOW', 0))
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode), 'Nonregular input: ' + str(path))
        if mode is not None:
            need(stat.S_IMODE(before.st_mode) == mode, 'Input mode differs: ' + str(path))
        with os.fdopen(fd, 'rb', closefd=False) as stream:
            raw = stream.read()
        need(len(raw) == before.st_size and stamp(os.fstat(fd)) == stamp(before)
             and stamp(path.lstat()) == stamp(before), 'Input changed during read: ' + str(path))
        return raw, stat.S_IMODE(before.st_mode)
    finally:
        os.close(fd)


def descriptor(path):
    need(path.is_absolute() and path.resolve(strict=True) == path, 'Redirected artifact: ' + str(path))
    fd = os.open(path, os.O_RDONLY | getattr(os, 'O_NOFOLLOW', 0))
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode), 'Nonregular artifact: ' + str(path))
        sha256 = hashlib.sha256()
        git_blob = hashlib.sha1(b'blob ' + str(before.st_size).encode() + b'\0')
        count = 0
        with os.fdopen(fd, 'rb', closefd=False) as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                count += len(chunk)
                sha256.update(chunk)
                git_blob.update(chunk)
        need(count == before.st_size and stamp(os.fstat(fd)) == stamp(before)
             and stamp(path.lstat()) == stamp(before), 'Artifact changed during read: ' + str(path))
        return {'path': str(path), 'bytes': count, 'sha256': sha256.hexdigest(),
                'git_blob': git_blob.hexdigest(), 'filesystem_mode': stat.S_IMODE(before.st_mode)}
    finally:
        os.close(fd)


def strict(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, 'Duplicate JSON key')
            result[key] = value
        return result
    def invalid(value):
        raise ValueError('Nonfinite JSON constant: ' + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)


def files_under(root):
    need(root.resolve(strict=True) == root and root.is_dir() and not root.is_symlink(),
         'Prepared output root is absent or redirected: ' + str(root))
    records = []
    for current, directories, files in os.walk(root, followlinks=False):
        parent = Path(current)
        need(parent.resolve(strict=True) == parent, 'Prepared directory redirected')
        for name in directories:
            path = parent / name
            need(not path.is_symlink() and path.is_dir() and path.resolve(strict=True) == path,
                 'Prepared output contains a redirected directory')
        for name in sorted(files):
            records.append(descriptor(parent / name))
    return sorted(records, key=lambda record: record['path'])



def exact(value, expected, label):
    need(type(value) is type(expected) and value == expected, 'Typed binding differs: ' + label)

def fields(value, expected, label):
    need(type(value) is dict, 'Object required: ' + label)
    for key, wanted in expected.items():
        exact(value.get(key), wanted, label + '.' + key)

def pin(value):
    need(type(value) is dict and type(value.get('bytes')) is int and value['bytes'] >= 0
         and type(value.get('sha256')) is str and HEX64.fullmatch(value['sha256']),
         'Invalid byte/SHA256 binding')
    blob = value.get('git_blob', value.get('blob'))
    need(type(blob) is str and HEX40.fullmatch(blob), 'Invalid Git blob binding')
    if 'git_blob' in value and 'blob' in value:
        exact(value['git_blob'], value['blob'], 'two Git blob spellings')
    return {'bytes': value['bytes'], 'sha256': value['sha256'], 'git_blob': blob}

def path_value(value):
    need(type(value) is str and '\0' not in value, 'Invalid absolute input path')
    path = Path(value)
    need(path.is_absolute() and str(path) == value and '..' not in path.parts,
         'Noncanonical absolute input path')
    return path

def relative(value):
    need(type(value) is str and value and '\0' not in value and '\\' not in value,
         'Invalid relative member path')
    name = PurePosixPath(value)
    need(not name.is_absolute() and '..' not in name.parts and '.' not in name.parts
         and name.as_posix() == value, 'Unsafe relative member path')
    return name

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(',', ':'), allow_nan=False) + '\n').encode('utf-8')

def allowed(path):
    need((path.is_relative_to(R) or path.is_relative_to(EXTERNAL))
         and not path.is_relative_to(OUT), 'Input is outside the two fixed custody namespaces')
    need(path.resolve(strict=True) == path, 'Input ancestry is redirected')

def remember(row):
    path = path_value(row['path'])
    allowed(path)
    need(set(row) == {'path', 'bytes', 'sha256', 'git_blob', 'filesystem_mode'}
         and type(row['filesystem_mode']) is int and 0 <= row['filesystem_mode'] <= 0o777,
         'Complete descriptor shape differs')
    now = path.lstat()
    need(stat.S_ISREG(now.st_mode) and now.st_size == row['bytes']
         and stat.S_IMODE(now.st_mode) == row['filesystem_mode'], 'Observed file metadata differs')
    state = stamp(now)
    if str(path) in WATCHED:
        need(WATCHED[str(path)] == (row, state), 'Previously held input changed')
    else:
        WATCHED[str(path)] = (dict(row), state)
    return row

def observe(path, expected=None, maximum=MAX_METADATA, mode=None):
    allowed(path)
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and 0 <= before.st_size <= maximum,
         'Input exceeds the declared size bound: ' + str(path))
    row = descriptor(path)
    if expected is not None:
        need(pin(row) == pin(expected), 'Exact input identity differs: ' + str(path))
        if 'path' in expected:
            exact(str(path), expected['path'], 'input path')
        if 'filesystem_mode' in expected:
            exact(row['filesystem_mode'], expected['filesystem_mode'], 'input mode')
    if mode is not None:
        exact(row['filesystem_mode'], mode, 'fixed input mode')
    need(stamp(before) == stamp(path.lstat()), 'Input changed during observation')
    return remember(row)

def contents(row):
    path = path_value(row['path'])
    raw, mode = read(path, row['filesystem_mode'])
    need(identity(raw) == pin(row) and mode == row['filesystem_mode'],
         'Complete source body differs: ' + str(path))
    remember(row)
    return raw

def embed(row, role):
    global TOTAL_BODY_BYTES
    name = row['path']
    need(row['bytes'] <= MAX_EMBEDDED_FILE, 'Required review body exceeds its exact single-file bound: ' + name)
    if name in RECORDS:
        need(RECORDS[name]['descriptor'] == row, 'A review path acquired a second identity')
        if role not in RECORDS[name]['roles']:
            RECORDS[name]['roles'].append(role)
        return
    key = row['sha256'] + ':' + row['git_blob'] + ':' + str(row['bytes'])
    if key not in BODIES:
        need(TOTAL_BODY_BYTES + row['bytes'] <= MAX_EMBEDDED_BYTES, 'Complete review bodies exceed aggregate bound')
        raw = contents(row)
        try:
            text = raw.decode('utf-8', errors='strict')
            need(text.encode('utf-8') == raw, 'UTF8 round trip differs')
            body = {'encoding': 'utf-8', 'complete_utf8': text}
        except UnicodeDecodeError:
            body = {'encoding': 'base64', 'complete_base64': base64.b64encode(raw).decode('ascii')}
        BODIES[key] = {'identity': pin(row), **body}
        TOTAL_BODY_BYTES += len(raw)
    RECORDS[name] = {'descriptor': dict(row), 'body_key': key,
                     'complete_body_available_in_carrier': True, 'roles': [role]}

def json_input(path, expected=None, mode=None, role=None):
    row = observe(path, expected, MAX_METADATA, mode)
    raw = contents(row)
    value = strict(raw)
    if role is not None:
        embed(row, role)
    return value, row



def bounded_tree(root):
    allowed(root)
    need(root.is_dir() and not root.is_symlink(), 'Expected input directory is absent')
    names, total, directories_seen = [], 0, 0
    for current, directories, files in os.walk(root, followlinks=False):
        parent = Path(current)
        need(parent.resolve(strict=True) == parent, 'Input directory redirected')
        directories_seen += 1
        need(directories_seen <= MAX_TREE_FILES, 'Too many input directories')
        for name in directories:
            path = parent / name
            need(path.resolve(strict=True) == path and path.is_dir() and not path.is_symlink(),
                 'Input contains a redirected directory')
        for name in files:
            path = parent / name
            value = path.lstat()
            need(stat.S_ISREG(value.st_mode) and not path.is_symlink(), 'Input contains a nonregular file')
            total += value.st_size
            names.append(str(path))
            need(len(names) <= MAX_TREE_FILES and total <= MAX_COLLECTION_BYTES,
                 'Bounded prepared-output enumeration exceeded its limit')
    rows = files_under(root)
    need(sorted(names) == [row['path'] for row in rows], 'Prepared tree changed during enumeration')
    for row in rows:
        remember(row)
    TREES[str(root)] = sorted(names)
    return rows

def guard_inputs():
    for name, (row, previous) in WATCHED.items():
        path = path_value(name)
        allowed(path)
        need(stamp(path.lstat()) == previous, 'Held input changed: ' + name)
    for name, previous in TREES.items():
        root = Path(name)
        current = []
        for directory, subdirectories, files in os.walk(root, followlinks=False):
            parent = Path(directory)
            need(parent.resolve(strict=True) == parent, 'Held tree ancestry changed')
            for entry in subdirectories:
                path = parent / entry
                need(path.resolve(strict=True) == path and path.is_dir() and not path.is_symlink(),
                     'Held directory changed')
            for entry in files:
                path = parent / entry
                need(path.is_file() and not path.is_symlink(), 'Held regular file changed')
                current.append(str(path))
        need(sorted(current) == previous, 'Held prepared-output membership changed')

def canonical_snapshot():
    result = {}
    for name, path, maximum in (
            ('head', TARGET / '.git/HEAD', 4096),
            ('index', TARGET / '.git/index', 32 * 1024**2),
            ('map', TARGET / MAP, 64 * 1024**2)):
        result[name] = pin(observe(path, maximum=maximum))
    need(result['map'] == MAP_PIN, 'Current canonical map differs from the source960 cut')
    refs = TARGET / '.git/refs'
    if refs.exists():
        result['refs'] = bounded_tree(refs)
    else:
        need(not refs.is_symlink(), 'Missing refs path is redirected')
        result['refs'] = None
    packed = TARGET / '.git/packed-refs'
    result['packed_refs'] = observe(packed, maximum=4 * 1024**2) if packed.exists() else None
    need(not packed.is_symlink(), 'Packed refs path is redirected')
    need(not (TARGET / '.git/index.lock').exists()
         and not (TARGET / '.git/index.lock').is_symlink(), 'Canonical index is being changed')
    return result

def output_guard():
    need(OWNED_OUTPUT is not None and OUT.resolve(strict=True) == OUT
         and not OUT.is_symlink() and OUT.is_dir()
         and (OUT.lstat().st_dev, OUT.lstat().st_ino) == OWNED_OUTPUT,
         'Lost ownership of the fixed fresh output directory')

def put(name, raw):
    global OUTPUT_SEQUENCE
    need(type(name) is str and Path(name).name == name and name not in {'.', '..'}, 'Unsafe output filename')
    output_guard()
    OUTPUT_SEQUENCE += 1
    temporary = OUT / (name + '.pending-' + str(OUTPUT_SEQUENCE))
    destination = OUT / name
    fd = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, 'O_NOFOLLOW', 0), 0o600)
    inode = os.fstat(fd)
    try:
        with os.fdopen(fd, 'wb', closefd=False) as stream:
            stream.write(raw)
            stream.flush()
            os.fchmod(fd, 0o600)
            os.fsync(fd)
        output_guard()
        need(stamp(os.fstat(fd)) == stamp(temporary.lstat()), 'Output temporary file changed')
        os.link(temporary, destination, follow_symlinks=False)
        need((destination.lstat().st_dev, destination.lstat().st_ino) == (inode.st_dev, inode.st_ino),
             'New output publication differs')
        temporary.unlink()
    finally:
        os.close(fd)
    result = descriptor(destination)
    need(pin(result) == identity(raw) and result['filesystem_mode'] == 0o600, 'Output readback differs')
    return result

def same_descriptor(expected, actual):
    need(pin(expected) == pin(actual), 'Descriptor identities differ')
    if 'path' in expected:
        exact(expected['path'], actual['path'], 'descriptor path')
    if 'filesystem_mode' in expected:
        exact(expected['filesystem_mode'], actual['filesystem_mode'], 'descriptor mode')

def current_guard_fields(context):
    return {name: context[name] for name in ('head', 'index', 'map')}

def add_custody(row, role, archive=None):
    entry = {'descriptor': dict(row), 'complete_body_embedded': False, 'qualification': role}
    if archive is not None:
        entry['original_archive'] = archive
    CUSTODY.append(entry)



def restored_context(request):
    restoration, restoration_row = json_input(RESTORATION, request['restoration_receipt'],
                                               role='actual new-host restoration receipt, not an original producer receipt')
    fields(restoration, {
        'schema': 'p196.new-source-preparation-workspace-restoration.v1',
        'status': 'NEW_SOURCE_PREPARATION_WORKSPACE_RESTORED_NOT_ACCEPTED',
        'executed': True, 'root': str(R), 'head': HEAD,
        'source_tree': TREE, 'map_git_blob': MAP_PIN['git_blob'],
        'tracked_entries': 19091, 'native_inputs': 7665,
        'new_workspace_created': True, 'component_applications': 0,
        'artifact_downloads': 0, 'git_fetches': 0, 'index_regenerations': 0,
        'native_verification': 'not-run', 'final_acceptance': False,
        'remote_ref_writes': 0, 'main_updated': False,
        'old_dd7_index_identity_claimed': False, 'historical_receipts_recreated': False,
        'complete_members_types_modes_bytes_verified': True,
        'new_materializer_index_restored_byte_identically': True,
        'original_receipts_preserved_byte_identically': True,
        'prepared_component_outcomes_retained_without_reexecution': True,
        'partial_or_failed_producer_phases_not_relabelled': True,
        'source_only': True, 'component_application': None, 'native_acceptance': None,
        'main_publication': None}, 'restoration')
    exact(restoration['restorer_source'], RESTORER_PIN, 'restorer source')
    materialization, materialization_row = json_input(MATERIALIZATION, MATERIALIZATION_PIN,
        role='complete original successful NEW materializer receipt, unchanged across restoration')
    fields(materialization, {
        'schema': 'p196.genuine-source-artifact-materialization-receipt.v1',
        'executed': True, 'status': 'passed', 'source_tree': TREE,
        'source_spec_git_blob': SPEC, 'map_git_blob': MAP_PIN['git_blob'],
        'tracked_entries': 19091, 'native_inputs': 7665,
        'old_raw_index_restored': False, 'actual_native_runs': 0}, 'materializer')
    same_descriptor(restoration['retained_materializer_receipt'], materialization_row)
    exact(restoration['source_guards'], materialization['final_source_guards'], 'restored original guards')
    for name, value in current_guard_fields(CANONICAL_BEFORE).items():
        exact(value, materialization['final_source_guards'][name], 'current source guard ' + name)
    request_path = path_value(restoration['request']['path'])
    exact(str(request_path), str(EXTERNAL / 'workspace_restoration_bindings/restorer-request.json'),
          'restorer request path')
    restore_request, restore_request_row = json_input(request_path, restoration['request'],
        role='actual request consumed by unchanged4dead restorer')
    fields(restore_request, {'schema': 'p196.new-source-preparation-workspace-restoration.request.v1',
                            'repository': 'taco-jpg/p196-algorithm'}, 'restorer request')
    exact(pin(restore_request['restorer_source']), RESTORER_PIN, 'request restorer')
    source_row = observe(path_value(restore_request['restorer_source']['path']),
                         restore_request['restorer_source'], mode=0o644)
    embed(source_row, 'complete exact executed restoration control')
    files = restore_request['files']
    need(set(files) == {'archive', 'manifest', 'export_receipt', 'provider_custody'},
         'Original restoration input roles differ')
    exact(pin(files['archive']), ORIGINAL_INNER_ARCHIVE, 'actual original inner source-workspace archive')
    same_descriptor(restoration['source_archive'], files['archive'])
    same_descriptor(restoration['source_manifest'], files['manifest'])
    manifest, manifest_row = json_input(path_value(files['manifest']['path']), files['manifest'],
        role='complete original exported workspace member manifest')
    exported, export_row = json_input(path_value(files['export_receipt']['path']), files['export_receipt'],
        role='complete original successful eaaa exporter receipt')
    derived, derived_row = json_input(path_value(files['provider_custody']['path']), files['provider_custody'],
        role='explicitly DERIVED provider custody, never relabelled as an original receipt')
    fields(exported, {'schema': 'p196.source-preparation-workspace-export.v1',
        'status': 'SOURCE_WORKSPACE_RETAINED_NOT_ACCEPTED', 'executed': True,
        'source_root': str(R), 'controller_commit': SOURCE_CONTROLLER,
        'run_id': '51768800602', 'run_attempt': '1',
        'all_archived_members_verified': True, 'native_verification': 'not-run',
        'final_acceptance': False, 'canonical_applications': 0, 'main_updated': False,
        'original_historical_receipts_recreated': False}, 'original exporter')
    exact(pin(exported['archive']), ORIGINAL_INNER_ARCHIVE, 'original archive identity')
    same_descriptor(exported['manifest'], {**manifest_row, 'path': 'workspace-members.json'})
    fields(manifest, {'schema': 'p196.actual-source-preparation-workspace-files.v1',
                     'root': str(R), 'original_raw_index_identity_claimed': False}, 'original member manifest')
    rows = manifest['files']
    need(type(rows) is list and len(rows) == manifest['member_count'] == exported['member_count'] == 26345,
         'Actual source960 member count differs')
    lookup = {}
    for row in rows:
        name = relative(row['path']).as_posix()
        need(name not in lookup and row['kind'] in {'file', 'directory', 'symlink'}
             and type(row['mode']) is int and 0 <= row['mode'] <= 0o777,
             'Invalid or repeated original workspace member')
        lookup[name] = row
    need(manifest['new_materializer_index'] == lookup['final_union/.git/index']
         and pin(lookup['final_union/.git/index']['identity']) == CANONICAL_BEFORE['index'],
         'Original NEW materializer index identity differs')
    fields(derived, {'schema': 'p196.actual-source-workspace-derived-custody.v1',
                     'derived_custody_not_original_receipt': True,
                     'root_approved_source_controller': SOURCE_CONTROLLER,
                     'whole_original_source_run_and_job_success_required': True,
                     'workspace_restoration_executed': False, 'native_verification_executed': False,
                     'original_receipts_recreated': False}, 'derived original-input custody')
    for role in ('archive', 'manifest', 'export_receipt'):
        same_descriptor(derived['selected_original_checkpoint_files'][role], files[role])
    for role in ('archive',):
        path = path_value(files[role]['path'])
        allowed(path)
        value = path.lstat()
        need(stat.S_ISREG(value.st_mode) and value.st_size == files[role]['bytes'],
             'Retained original archive is absent or its size differs')
        REFERENCED_LARGE[str(path)] = stamp(value)
    archive_custody = {
        'source_export_controller': SOURCE_CONTROLLER, 'original_source_run': 51768800602,
        'original_job': 160040977438, 'original_artifact': 17842043351,
        'inner_archive': files['archive'], 'member_manifest': files['manifest'],
        'outer_zip': ORIGINAL_OUTER_ZIP,
        'verification': 'Original authenticated intake and unchanged4dead complete restoration verified the archive bytes. This carrier reuses those exact bound receipts and does not rehash or embed the 1.3GB archives.',
        'original_index_claim': 'NEW_MATERIALIZER_INDEX_ONLY',
        'native_or_component_acceptance': False}
    return {'restoration': restoration, 'restoration_row': restoration_row,
            'materialization': materialization, 'materialization_row': materialization_row,
            'restore_request': restore_request, 'restore_request_row': restore_request_row,
            'manifest': manifest, 'lookup': lookup, 'derived': derived,
            'archive': archive_custody}



def external_provenance(request, context):
    binding, binding_row = json_input(BINDING, request['binding_receipt'],
        role='actual external restoration binding, distinct from original source receipts')
    fields(binding, {'schema': 'p196.actual-workspace-restoration-request-binding.v1',
        'status': 'BOUND_RESTORER_REQUEST_NOT_EXECUTED', 'executed': True,
        'successful_source_controller': SOURCE_CONTROLLER,
        'derived_custody_not_original_receipt': True, 'workspace_restorations': 0,
        'canonical_writes': 0, 'native_runs': 0, 'remote_ref_writes': 0,
        'artifact_downloads': 0, 'original_receipts_recreated': False,
        'exact_original_files_preserved': True, 'original_workspace_index_regenerated': False,
        'native_acceptance': None, 'main_publication': None}, 'actual binder')
    exact(pin(binding['binder_source']), BINDER_PIN, 'executed restoration binder')
    exact(pin(binding['restorer_source']), RESTORER_PIN, 'binder restorer')
    same_descriptor(binding['restorer_request'], context['restore_request_row'])
    same_descriptor(binding['derived_provider_custody'], context['restore_request']['files']['provider_custody'])
    for role in ('archive', 'manifest', 'export_receipt'):
        same_descriptor(binding['selected_original_checkpoint_files'][role],
                        context['restore_request']['files'][role])
    source_row = observe(path_value(binding['binder_source']['path']), binding['binder_source'], mode=0o644)
    embed(source_row, 'complete exact executed restoration-request binder')
    root_request, _ = json_input(path_value(binding['request']['path']), binding['request'],
        role='actual root-approved restoration binding request')
    exact(pin(root_request['intake_source']), INTAKE_PIN, 'executed one-artifact intake source')
    for label, expected in [('intake_source', INTAKE_PIN), ('restorer_source', RESTORER_PIN)]:
        row = observe(path_value(root_request[label]['path']), root_request[label], mode=0o644)
        exact(pin(row), expected, label)
        embed(row, 'complete runtime control source: ' + label)
    for name, descriptor_value in root_request['helper_sources'].items():
        row = observe(path_value(descriptor_value['path']), descriptor_value, mode=0o644)
        embed(row, 'complete unchanged restoration helper source: ' + name)
    intake, intake_row = json_input(INTAKE / 'receipt.json', request['intake_receipt'],
        role='actual external authenticated single-artifact intake receipt')
    same_descriptor(binding['original_intake_receipt'], intake_row)
    intake_request, intake_request_row = json_input(INTAKE / 'request.json',
        binding['original_intake_request'], role='actual external intake request, unchanged')
    fields(intake, {'schema': 'p196.continuation-artifact-intake.v1',
        'status': 'passed', 'executed': True, 'canonical_writes': 0,
        'native_runs': 0, 'remote_ref_writes': 0,
        'original_receipts_recreated': False, 'main_publication': False}, 'actual intake')
    exact(intake['request'], pin(intake_request_row), 'intake request body')
    exact(intake['controller'], intake_request['controller'], 'intake controller')
    fields(intake_request['controller'], {
        'repository': 'taco-jpg/p196-algorithm',
        'ref': 'refs/heads/maintenance/subject-migration-final-continuation-20261225',
        'job': 'final_prepare', 'execution_owner': 'agent:99'}, 'actual current controller')
    exact(intake_request['controller']['commit'], os.environ.get('GITHUB_SHA'), 'actual current controller commit')
    execution = intake['execution']
    exact(execution['controller_commit'], os.environ.get('GITHUB_SHA'), 'actual intake execution commit')
    exact(execution['job'], os.environ.get('GITHUB_JOB'), 'actual intake job')
    exact(str(execution['run_id']), os.environ.get('GITHUB_RUN_ID'), 'actual intake run')
    exact(str(execution['run_attempt']), os.environ.get('GITHUB_RUN_ATTEMPT'), 'actual intake attempt')
    need(type(intake['artifacts']) is list and len(intake['artifacts']) == 1
         and type(intake_request['artifacts']) is list and len(intake_request['artifacts']) == 1,
         'Single source-workspace intake universe required')
    item = intake['artifacts'][0]
    fields(item, {'label': 'source-workspace',
        'status': 'AUTHENTICATED_BYTES_EXTRACTED_NOT_EXECUTED',
        'authenticated_acquisition': True, 'safe_extraction': True}, 'original artifact intake')
    exact(item['request'], intake_request['artifacts'][0], 'original artifact request')
    fields(item['request'], {'label': 'source-workspace', 'run_id': 51768800602,
        'attempt': 1, 'job_id': 160040977438, 'controller_commit': SOURCE_CONTROLLER,
        'artifact_id': 17842043351, 'artifact_name': 'p196-source-preparation-51768800602-1',
        'zip': ORIGINAL_OUTER_ZIP}, 'original source960 artifact')
    roles = {'provider-run.json', 'provider-job.json', 'provider-jobs.json', 'provider-artifact.json'}
    need(set(item['provider_metadata']) == roles and set(binding['original_provider_files']) == roles,
         'Four genuine raw provider records are required')
    provider = {}
    for name in sorted(roles):
        path = INTAKE / 'source-workspace' / name
        value, row = json_input(path, binding['original_provider_files'][name],
            role='complete raw authenticated original source provider response: ' + name)
        exact(pin(row), pin(item['provider_metadata'][name]), 'raw provider digest')
        exact(contents(row).decode('utf-8'), context['derived']['original_provider_complete_utf8'][name],
              'raw provider body preserved in derived custody')
        provider[name] = value
    fields(provider['provider-run.json'], {'id': 51768800602, 'run_attempt': 1,
        'head_sha': SOURCE_CONTROLLER, 'status': 'completed', 'conclusion': 'success'}, 'original source run')
    fields(provider['provider-job.json'], {'id': 160040977438, 'run_id': 51768800602,
        'run_attempt': 1, 'name': 'final_prepare', 'head_sha': SOURCE_CONTROLLER,
        'status': 'completed', 'conclusion': 'success'}, 'original source job')
    fields(provider['provider-artifact.json'], {'id': 17842043351,
        'name': 'p196-source-preparation-51768800602-1', 'size_in_bytes': ORIGINAL_OUTER_ZIP['bytes'],
        'digest': 'sha256:' + ORIGINAL_OUTER_ZIP['sha256']}, 'original source artifact')
    steps = [row for row in provider['provider-job.json']['steps']
             if row.get('name') == 'Retain the actual workspace and every completed preparation']
    need(len(steps) == 1 and steps[0].get('status') == 'completed'
         and steps[0].get('conclusion') == 'success', 'Original exporter step is not successful')
    exact(binding['original_exporter_step'], steps[0], 'original exporter step binding')
    extraction, extraction_row = json_input(path_value(binding['original_extraction_manifest']['path']),
        binding['original_extraction_manifest'], role='complete original safe-extraction member manifest')
    same_descriptor(context['derived']['original_extraction_manifest'], extraction_row)
    exact(binding['actual_checkpoint_prefix'], context['derived']['actual_checkpoint_prefix'],
          'actual extraction prefix')
    for value in (context['restoration']['source_check'],):
        json_input(path_value(value['path']), value,
            role='actual restored HEAD/index/staged89f8/native7665 source observation')
    return {'binding_receipt': binding_row, 'intake_receipt': intake_row,
            'intake_request': intake_request_row, 'extraction_manifest': extraction_row,
            'actual_current_controller': intake['controller'],
            'source_provider_files': binding['original_provider_files'],
            'source_exporter_step': steps[0]}



def original_prepared_outputs(context):
    receipt, receipt_row = json_input(PREPARATION / 'receipt.json', SOURCE_RECEIPT_PIN, 0o644,
        'complete original source960 coordinator receipt, never rerun')
    fields(receipt, {
        'schema': 'p196.source-preparation.coordinator-receipt.v1',
        'executed': True, 'status': 'PREPARED_UNAPPLIED', 'source': COORDINATOR_PIN,
        'canonical_map_index_HEAD_refs_unchanged': True, 'native_input_count': 7665,
        'canonical_writes': 0, 'applier_invocations': 0, 'builder_invocations': 0,
        'native_runs': 0, 'fixture_runs': 0, 'ref_writes': 0, 'artifact_downloads': 0,
        'materializer_invocations': 0, 'history_collector_invocations': 0,
        'actual_independent_component_acceptance': None, 'actual_native_acceptance': None,
        'original_cef7_or_NAV02_identity_claimed': False, 'P196': 'UNRESOLVED'}, 'original coordinator')
    exact(receipt['before'], receipt['after'], 'original coordinator before/after observation')
    fields(receipt['expected_source_cut'], {
        'executed': True, 'status': 'passed', 'source_tree': TREE,
        'source_spec_git_blob': SPEC, 'map_git_blob': MAP_PIN['git_blob'],
        'tracked_entries': 19091, 'native_inputs': 7665}, 'original source cut')
    same_descriptor(receipt['actual_materializer_receipt'], context['materialization_row'])
    source_row = observe(R / 'continuation_preparation_01/controls/prepare_source_components.py',
                         COORDINATOR_PIN, mode=0o644)
    embed(source_row, 'complete unchanged5500 coordinator source; not executed by this carrier')
    collection, collection_row = json_input(PREPARATION / 'prepared-output-collection.json',
        COLLECTION_PIN, 0o644, 'complete original db943 prepared-output collection')
    same_descriptor(receipt['prepared_output_collection'], collection_row)
    fields(collection, {
        'schema': 'p196.source-preparation.prepared-output-collection.v1',
        'status': 'ACTUAL_PREPARED_OUTPUTS_UNAPPLIED',
        'roots': [str(path) for path in COLLECTION_ROOTS],
        'applier_invocations': 0, 'builder_invocations': 0,
        'actual_independent_component_acceptance': None}, 'original prepared collection')
    listed = collection['files']
    need(type(listed) is list and 0 < len(listed) <= MAX_TREE_FILES
         and len(listed) == collection['file_count'], 'Original collection file census differs')
    lookup = {}
    for row in listed:
        name = row['path']
        need(name not in lookup, 'Repeated original collection path')
        path = path_value(name)
        need(any(path.is_relative_to(root) for root in COLLECTION_ROOTS)
             or path == DOC_WORK / 'RECOVERY.md', 'Unexpected original collection path')
        lookup[name] = row
        member = context['lookup'].get(path.relative_to(R).as_posix())
        need(member is not None and member['kind'] == 'file'
             and member['mode'] == row['filesystem_mode']
             and pin(member['identity']) == pin(row), 'Original archive member does not bind collected output')
    need(sum(row['bytes'] for row in listed) == collection['total_bytes'] <= MAX_COLLECTION_BYTES,
         'Original collection byte census differs')
    observed = []
    for root in COLLECTION_ROOTS:
        observed.extend(bounded_tree(root))
    observed.append(observe(DOC_WORK / 'RECOVERY.md'))
    need(len(observed) == len(lookup)
         and {row['path']: row for row in observed} == lookup,
         'Actual prepared output bodies/modes or full membership differ from original collection')
    for key in ('capture_seal', 'constant_builder_port', 'three_document_preparation', 'report170_preparation'):
        referenced = receipt[key]
        need(referenced['path'] in lookup, 'Original completed component receipt is outside collection')
        same_descriptor(referenced, lookup[referenced['path']])
    review, review_row = json_input(PREPARATION / 'bounded-review-files.json',
        receipt['bounded_review_files'], 0o644, 'complete original bounded-review-files selection')
    fields(review, {'schema': 'p196.source-preparation.bounded-review-file-list.v1',
        'status': 'ACTUAL_PREPARED_INPUTS_AWAITING_INDEPENDENT_REVIEW',
        'actual_independent_component_acceptance': None}, 'original review selection')
    for key, source_key in [('capture_seal', 'capture_seal'), ('constant_port', 'constant_builder_port'),
                            ('three_document_receipt', 'three_document_preparation'),
                            ('report170_receipt', 'report170_preparation')]:
        exact(review[key], receipt[source_key], 'review receipt ' + key)
    report_selected = {
        'preparation-receipt.json', 'control_v2/apply.py',
        'packet/application.json', 'packet/preservation-operations.json',
        'packet/input-identities.json', 'review/map-splices.json',
        'review/prepared-source-pin-spans.json'}
    required = set()
    large = set()
    for name in lookup:
        path = Path(name)
        if (path.is_relative_to(CAPTURE) or path.is_relative_to(BUILDER_PORT)
                or path.is_relative_to(DOC_WORK / 'packet') or path.is_relative_to(DOC_WORK / 'control')):
            required.add(name)
        elif path.is_relative_to(REPORT_COMPONENT):
            relative_name = path.relative_to(REPORT_COMPONENT).as_posix()
            if relative_name in {'review/map.before', 'review/map.after-unapplied', 'review/index.before'}:
                large.add(name)
            if relative_name in report_selected or relative_name.startswith('packet/provenance/'):
                required.add(name)
    rows = review['files']
    need(type(rows) is list and len(rows) == review['file_count']
         and len({row['path'] for row in rows}) == len(rows)
         and {row['path'] for row in rows} == required,
         'Original complete bounded-review selection differs from unchanged5500 rules')
    for row in rows:
        exact({key: row[key] for key in lookup[row['path']]}, lookup[row['path']], 'review selected descriptor')
        exact(row['complete_body_embedded'], False, 'original list is not a body carrier')
        embed(lookup[row['path']], row['review_role'])
    large_rows = review['full_map_and_raw_index_custody']
    need(type(large_rows) is list and len(large_rows) == len(large)
         and {row['path'] for row in large_rows} == large, 'Original map/index custody universe differs')
    for row in large_rows:
        exact({key: row[key] for key in lookup[row['path']]}, lookup[row['path']], 'large original descriptor')
        add_custody(lookup[row['path']],
            'Complete bytes verified against db943 and original source960 member manifest; full body retained in the exact original workspace archive, not embedded in this bounded carrier.',
            context['archive'])
    omitted = []
    for name in sorted(set(lookup) - required - large):
        omitted.append({'descriptor': lookup[name], 'qualification':
            'Complete bytes and mode were verified against the original collection and source960 archive. Not selected by the original bounded-review list; earlier DATA remains separately reviewed.'})
    return {'receipt': receipt_row, 'collection': collection_row, 'bounded_review_files': review_row,
            'all_collected_files_verified': len(listed),
            'all_collected_bytes_verified': collection['total_bytes'],
            'selected_complete_body_paths': sorted(required),
            'not_selected_by_original_review_list': omitted,
            'native_or_component_acceptance_inferred': False}



def operational_prepared_outputs(request, context):
    caller, caller_row = json_input(OP6_CALLER / 'receipt.json', request['operational6_receipt'],
        role='actual operational6 installer/preparer caller receipt; not an application')
    fields(caller, {
        'schema': 'p196.operational-custody-six.restored-caller.v1',
        'status': 'PREPARED_UNAPPLIED_PENDING_ACTUAL_COMPONENT_REVIEW', 'executed': True,
        'caller': OP6_CALLER_PIN, 'source_tree': TREE, 'tracked_entries': 19091,
        'native_inputs': 7665, 'installed_count': 14,
        'complete_source_file_rows_equal_after': True, 'raw_index_and_refs_unchanged': True,
        'installed_bytes_and_modes_unchanged': True, 'canonical_writes': 0,
        'canonical_object_imports': 0, 'staging_calls': 0, 'transaction_calls': 0,
        'native_runs': 0, 'tests_run': 0, 'artifact_acquisitions': 0, 'remote_ref_writes': 0,
        'actual_independent_component_review': None, 'canonical_application': None,
        'P196': 'UNRESOLVED'}, 'operational6 caller')
    exact(caller['controller_commit'], os.environ.get('GITHUB_SHA'), 'operational6 current controller')
    same_descriptor(caller['restoration_receipt'], context['restoration_row'])
    same_descriptor(caller['preserved_original_materialization_receipt'], context['materialization_row'])
    exact(caller['source_guards_before'], context['materialization']['final_source_guards'], 'op6 before guards')
    exact(caller['source_guards_after'], caller['source_guards_before'], 'op6 after guards')
    all_rows = bounded_tree(OP6)
    all_lookup = {row['path']: row for row in all_rows}
    installed = caller['installed_records']
    need(type(installed) is list and len(installed) == 14
         and len({row['path'] for row in installed}) == 14, 'Exactly fourteen installed original controls/data required')
    for row in installed:
        path = path_value(row['path'])
        need(path.is_relative_to(OP6) and path != OP6
             and row['path'] in all_lookup, 'Operational installed source escaped its fixed namespace')
        current = all_lookup[row['path']]
        exact(pin(current), pin(row), 'operational installed source digest')
        exact(current['filesystem_mode'], row['mode'], 'operational installed source mode')
    preparation, preparation_row = json_input(OP6_COMPONENT / 'preparation-receipt.json',
        caller['actual_preparation_receipt'], role='actual six-row append preparation receipt; unapplied')
    fields(preparation, {
        'schema': 'p196.operational-custody-six.actual-preparation.v1',
        'executed': True, 'status': 'PREPARED_UNAPPLIED',
        'component': str(OP6_COMPONENT), 'target': str(TARGET),
        'base_commit': '517b895d18591aaa1fb7730d1e016de89cc23153',
        'source_tree_at_preparation': TREE, 'payloads': 6, 'payload_bytes': 2781421,
        'new_files_appends': 6, 'existing_replacements': 0, 'native_inputs': 7665,
        'native_input_identity_sha256': NATIVE_IDENTITY,
        'source_pin_substitutions': 3, 'source_pin_inverse_equal': True,
        'complete_map_preimages_retained': True, 'complete_index_preimage_retained': True,
        'opaque_original_bodies_rewritten': False, 'raw_zip_acquisitions': 0,
        'historical_outcomes_relabelled': False, 'canonical_writes': 0,
        'canonical_object_imports': 0, 'staging_calls': 0, 'transaction_calls': 0,
        'native_runs': 0, 'tests_run': 0, 'remote_refs_changed': 0,
        'actual_independent_component_review': None, 'canonical_application': None,
        'source_preparer': OP6_PREPARER_PIN}, 'operational6 preparation')
    exact(preparation['source_guards'], caller['source_guards_before'], 'prepared source guards')
    same_descriptor(preparation['actual_source_materialization_receipt'], context['materialization_row'])
    applier_row = observe(OP6_COMPONENT / 'control_v2/apply.py', preparation['applier'], mode=0o644)
    embed(applier_row, 'complete actual prepared operational6 applier; never invoked by this carrier')
    same_descriptor(caller['actual_prepared_applier'], applier_row)
    input_ids, input_ids_row = json_input(OP6_COMPONENT / 'packet/input-identities.json',
        preparation['input_identities'], 0o644, 'complete actual operational6 input identity manifest')
    same_descriptor(caller['actual_prepared_input_manifest'], input_ids_row)
    fields(input_ids, {'schema': 'p196.operational-custody-six.input-identities.v1',
                     'base_commit': '517b895d18591aaa1fb7730d1e016de89cc23153'}, 'operational6 pins')
    rows = input_ids['files']
    need(type(rows) is list and len(rows) == 18
         and len({row['path'] for row in rows}) == 18, 'Complete eighteen-file original component pin set required')
    packet_lookup = {}
    for row in rows:
        name = relative(row['path']).as_posix()
        path = OP6_COMPONENT / 'packet' / name
        exact(row['mode'], '100644', 'component Git mode')
        need(str(path) in all_lookup, 'Pinned operational component input absent')
        current = all_lookup[str(path)]
        exact(pin(row), pin(current), 'operational packet identity')
        exact(current['filesystem_mode'], 0o644, 'operational packet filesystem mode')
        packet_lookup[name] = current
    packet_paths = {name for name in all_lookup if Path(name).is_relative_to(OP6_COMPONENT / 'packet')}
    need(packet_paths == {row['path'] for row in packet_lookup.values()} | {str(OP6_COMPONENT / 'packet/input-identities.json')},
         'Actual operational packet contains an unaccounted or missing file')
    application, _ = json_input(OP6_COMPONENT / 'packet/application.json',
        packet_lookup['application.json'], role='complete actual operational6 application manifest')
    operations, _ = json_input(OP6_COMPONENT / 'packet/preservation-operations.json',
        packet_lookup['preservation-operations.json'], role='complete actual six append preservation operations')
    fields(application, {'schema': 'p196.operational-custody-six.application.v1',
        'base_commit': '517b895d18591aaa1fb7730d1e016de89cc23153',
        'target': str(TARGET), 'expected_head': HEAD,
        'actual_independent_component_review': None, 'canonical_application': None}, 'op6 application')
    need(type(application['files']) is list and len(application['files']) == 6
         and type(operations['operations']) is list and len(operations['operations']) == 6,
         'Exactly six actual append operations required')
    fields(operations, {'base_commit': '517b895d18591aaa1fb7730d1e016de89cc23153',
                        'map_path': MAP}, 'op6 preservation operations')
    scope = {row['path']: row for row in preparation['source_scope']}
    need(len(scope) == 6, 'Prepared original six-body scope differs')
    payload_names = set()
    selected_destinations = set()
    for item, operation in zip(application['files'], operations['operations']):
        name = relative(item['path']).as_posix()
        need(name.startswith('docs/audit/history/operational-custody/')
             and name not in selected_destinations and name in scope, 'Unexpected operational custody destination')
        selected_destinations.add(name)
        fields(item, {'operation': 'add', 'accounting_collection': 'new_files',
                      'baseline_absent': True, 'before': None}, 'six-body addition')
        fields(operation, {'operation': 'append', 'collection': 'new_files',
                           'selector': {'path': name}, 'before': None}, 'six-body append')
        payload = relative(item['payload']).as_posix()
        row_path = relative(item['preservation_after']).as_posix()
        need(payload in packet_lookup and row_path in packet_lookup
             and operation['after_file'] == row_path, 'Actual append payload/row binding differs')
        exact(pin(packet_lookup[payload]), pin(item['after']), 'six-body final payload identity')
        exact(pin(scope[name]), pin(item['after']), 'six original DATA payload identities')
        payload_names.add(str(OP6_COMPONENT / 'packet' / payload))
        row_value, row_descriptor = json_input(OP6_COMPONENT / 'packet' / row_path,
            packet_lookup[row_path], role='complete actual appended preservation row')
        canonical = json.dumps(row_value, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode('utf-8')
        need(hashlib.sha256(canonical).hexdigest() == operation['after_canonical_sha256'],
             'Actual append row canonical hash differs')
    native, native_row = json_input(OP6_COMPONENT / 'packet/native/native-input-inventory.json',
        NATIVE_PIN, 0o644, 'unchanged original native inventory; complete body alias allowed')
    need(type(native['repository_inputs']) is list and len(native['repository_inputs']) == 7665
         and native['native_input_identity_sha256'] == NATIVE_IDENTITY,
         'Operational native inventory does not retain the fixed universe')
    splices, splices_row = json_input(OP6_COMPONENT / 'review/map-splices.json',
        role='complete actual bounded map splices and retained original inverse statement')
    fields(splices, {'full_byte_inverse_verified': True, 'applied': False}, 'op6 splice receipt')
    before_map = all_lookup[str(OP6_COMPONENT / 'review/map.before')]
    after_map = all_lookup[str(OP6_COMPONENT / 'review/map.after-unapplied')]
    before_index = all_lookup[str(OP6_COMPONENT / 'review/index.before')]
    exact(pin(before_map), MAP_PIN, 'actual complete op6 map preimage')
    exact(pin(before_index), CANONICAL_BEFORE['index'], 'actual complete op6 index preimage')
    exact(pin(splices['before']), pin(before_map), 'map-splice before body')
    exact(pin(splices['after']), pin(after_map), 'map-splice after body')
    excluded = {str(OP6_COMPONENT / 'review/map.before'),
                str(OP6_COMPONENT / 'review/map.after-unapplied'),
                str(OP6_COMPONENT / 'review/index.before'), str(OP6_CALLER / 'before/index')}
    source_payload_ids = {tuple(pin(scope[name]).values()) for name in scope}
    for row in all_rows:
        if row['path'] in excluded or row['path'] in payload_names or tuple(pin(row).values()) in source_payload_ids:
            add_custody(row,
                'Actual bytes and mode were verified in the prepared operational workspace. This body is not embedded; the complete file must remain in the subsequent whole-workspace export/artifact. No future archive/run/upload identity is claimed here.')
        else:
            embed(row, 'complete actual operational6 control, request, original provenance, source pins, phase or review evidence')
    phase = caller['phase']
    for key in ('launcher', 'phase', 'log'):
        row = observe(path_value(phase[key]['path']), phase[key])
        embed(row, 'actual operational6 execution evidence: ' + key)
    phase_value, _ = json_input(path_value(phase['phase']['path']), phase['phase'])
    fields(phase_value, {'schema_version': 1, 'phase': 'prepare-operational-custody-six',
        'status': 'passed', 'returncode': 0, 'runner_exit_code': 0,
        'argv_exact': True, 'interruption_signal': None}, 'actual operational6 phase')
    return {'caller_receipt': caller_row, 'actual_preparation_receipt': preparation_row,
            'actual_applier': applier_row, 'actual_input_identities': input_ids_row,
            'actual_map_splices': splices_row, 'all_component_and_caller_files_verified': len(all_rows),
            'unchanged_known_DATA_payloads_not_embedded': sorted(payload_names),
            'large_file_custody_status': 'CURRENT_WORKSPACE_BYTES_VERIFIED_SUBSEQUENT_EXPORT_REQUIRED',
            'actual_component_acceptance': None, 'canonical_application': None}



def frame_transport(raw, compressed, source_pin):
    need(gzip.decompress(compressed) == raw, 'Compressed review carrier round trip differs')
    data = base64.b64encode(compressed).decode('ascii')
    chunks = [data[offset:offset + FRAME_CHARS] for offset in range(0, len(data), FRAME_CHARS)]
    need(chunks and len(chunks) <= 512, 'Framed carrier exceeds bounded part count')
    begin = {'kind': 'BEGIN', 'schema': 'p196.review-carrier-stdout.v1', 'parts': len(chunks),
             'encoding': 'gzip+base64', 'uncompressed': identity(raw), 'compressed': identity(compressed),
             'carrier_source': source_pin,
             'status': 'COMPLETE_REVIEW_INPUT_NOT_COMPONENT_NATIVE_OR_MAIN_ACCEPTANCE'}
    lines = [FRAME_PREFIX + ' ' + encoded(begin).decode('utf-8').rstrip('\n')]
    for number, chunk in enumerate(chunks, 1):
        value = {'kind': 'PART', 'sequence': number, 'parts': len(chunks),
                 'base64_sha256': hashlib.sha256(chunk.encode('ascii')).hexdigest(), 'base64': chunk}
        lines.append(FRAME_PREFIX + ' ' + encoded(value).decode('utf-8').rstrip('\n'))
    end = {'kind': 'END', 'parts': len(chunks), 'uncompressed': identity(raw), 'compressed': identity(compressed),
           'complete': True, 'component_acceptance': None, 'native_acceptance': None, 'main_publication': None}
    lines.append(FRAME_PREFIX + ' ' + encoded(end).decode('utf-8').rstrip('\n'))
    framed = ('\n'.join(lines) + '\n').encode('utf-8')
    need(len(framed) <= MAX_STDOUT_BYTES, 'Complete framed stdout exceeds6MiB; retain full local carrier and fail without truncation')
    return framed, {'parts': len(chunks), 'stdout_bytes': len(framed),
                    'stdout_sha256': hashlib.sha256(framed).hexdigest(),
                    'prefix': FRAME_PREFIX, 'encoding': 'gzip+base64',
                    'uncompressed': identity(raw), 'compressed': identity(compressed)}

def build(args):
    global OWNED_OUTPUT, STARTED, CANONICAL_BEFORE
    STARTED = time.monotonic()
    need(sys.platform == 'linux' and sys.flags.isolated == 1 and sys.flags.optimize == 0
         and sys.dont_write_bytecode, 'Explicit nonoptimized python3 -I -B invocation required')
    for name, expected in [('GIT_OPTIONAL_LOCKS', '0'), ('GIT_NO_LAZY_FETCH', '1'), ('PYTHONOPTIMIZE', '0')]:
        exact(os.environ.get(name), expected, 'read-only environment ' + name)
    exact(os.environ.get('GITHUB_REPOSITORY'), 'taco-jpg/p196-algorithm', 'actual repository')
    exact(os.environ.get('GITHUB_REF'), 'refs/heads/maintenance/subject-migration-final-continuation-20261225',
          'actual preparation ref')
    exact(os.environ.get('GITHUB_JOB'), 'final_prepare', 'actual preparation job')
    need(HEX40.fullmatch(os.environ.get('GITHUB_SHA', '')), 'Actual controller commit required')
    exact(str(args.output), str(OUT), 'fixed output path')
    need(EXTERNAL.resolve(strict=True) == EXTERNAL and EXTERNAL.is_dir()
         and R.resolve(strict=True) == R and R.is_dir() and TARGET.resolve(strict=True) == TARGET,
         'Actual external and restored roots must be real')
    need(not OUT.exists() and not OUT.is_symlink() and OUT.parent.resolve(strict=True) == EXTERNAL,
         'Fresh external review output is required')
    need(args.request.is_absolute() and args.request.is_relative_to(EXTERNAL)
         and not args.request.is_relative_to(OUT) and HEX64.fullmatch(args.request_sha256),
         'Bound request must be outside canonical/restoration output')
    request_row = observe(args.request, maximum=262144)
    exact(request_row['sha256'], args.request_sha256, 'actual request SHA256')
    request_raw = contents(request_row)
    request = strict(request_raw)
    expected_keys = {'schema', 'self_source', 'restoration_receipt', 'binding_receipt',
                     'intake_receipt', 'operational6_receipt'}
    need(type(request) is dict and set(request) == expected_keys
         and request['schema'] == 'p196.restored-source-review-carrier.request.v1',
         'Exact fixed carrier request shape required')
    locations = {'self_source': SELF, 'restoration_receipt': RESTORATION,
                 'binding_receipt': BINDING, 'intake_receipt': INTAKE / 'receipt.json',
                 'operational6_receipt': OP6_CALLER / 'receipt.json'}
    for name, path in locations.items():
        row = request[name]
        need(type(row) is dict
             and set(row) == {'path', 'bytes', 'sha256', 'git_blob', 'filesystem_mode'},
             'All actual identity/mode fields must be bound: ' + name)
        pin(row)
        exact(row['path'], str(path), 'fixed request path ' + name)
        need(type(row['filesystem_mode']) is int and 0 <= row['filesystem_mode'] <= 0o777,
             'Actual descriptor mode remains unbound')
    exact(request['self_source']['filesystem_mode'], 0o644, 'installed carrier source mode')
    exact(str(Path(__file__).absolute()), str(SELF), 'actual installed carrier path')
    self_row = observe(SELF, request['self_source'], mode=0o644)
    self_raw = contents(self_row)
    os.umask(0o077)
    OUT.mkdir(mode=0o700)
    OWNED_OUTPUT = (OUT.lstat().st_dev, OUT.lstat().st_ino)
    put('request.original.json', request_raw)
    put('executed-source.py', self_raw)
    embed(self_row, 'complete exact carrier source, executed only as a read-only transport')
    embed(request_row, 'complete actual root-bound carrier request')
    CANONICAL_BEFORE = canonical_snapshot()
    context = restored_context(request)
    external = external_provenance(request, context)
    original = original_prepared_outputs(context)
    operational = operational_prepared_outputs(request, context)
    guard_inputs()
    for name, previous in REFERENCED_LARGE.items():
        path = path_value(name)
        allowed(path)
        need(stamp(path.lstat()) == previous, 'Retained original archive custody changed')
    after = canonical_snapshot()
    exact(after, CANONICAL_BEFORE, 'read-only carrier before/after canonical guards')
    guard_inputs()
    observations = {
        'schema': 'p196.review-carrier.input-observations.v1',
        'files': [{'descriptor': row, 'stat': list(state)} for row, state in WATCHED.values()],
        'tree_memberships': TREES, 'referenced_archives_not_rehashed': [
            {'path': name, 'stat': list(value)} for name, value in REFERENCED_LARGE.items()],
        'canonical_before': CANONICAL_BEFORE, 'canonical_after': after,
        'all_held_inputs_unchanged': True}
    observation_row = put('input-observations.json', encoded(observations))
    carrier = {
        'schema': 'p196.actual-restored-source-review-carrier.v1',
        'status': 'COMPLETE_REVIEW_INPUT_UNAPPLIED_NOT_ACCEPTED', 'executed': True,
        'created_at_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
        'source': pin(self_row), 'actual_request': request_row,
        'actual_source_cut': {'head': HEAD, 'staged_tree': TREE, 'map': MAP_PIN,
                              'tracked_entries': 19091, 'native_inputs': 7665},
        'original_source960_stdout_observation': SOURCE_OBSERVATION,
        'original_prepared_output_validation': original,
        'actual_new_host_restoration': context['restoration_row'],
        'actual_external_provenance': external,
        'actual_operational6_preparation': operational,
        'complete_records': [RECORDS[name] for name in sorted(RECORDS)],
        'complete_unique_bodies': BODIES,
        'complete_record_count': len(RECORDS), 'unique_body_count': len(BODIES),
        'unique_body_bytes': TOTAL_BODY_BYTES,
        'body_alias_rule': 'Each complete record resolves to one exact bytes/SHA256/Git-blob body in this carrier. Filesystem mode remains in each logical descriptor; aliases never discard a body or provenance.',
        'qualified_full_archive_custody': CUSTODY,
        'original_source_workspace_archive': context['archive'],
        'new_operational_workspace_export': {
            'status': 'NOT_OBSERVED_BY_THIS_CARRIER',
            'requirement': 'Retain every unembedded operational file and this complete carrier in the subsequent full workspace export and actual provider artifact. No future archive/run/artifact identity is supplied here.'},
        'actual_input_observations': observation_row,
        'canonical_guards_unchanged': True, 'raw_index_regenerated': False,
        'native_input_universe_changed': False, 'original_receipts_recreated': False,
        'original_failure_statuses_relabelled': False,
        'canonical_writes': 0, 'coordinator_or_preparer_runs': 0, 'transaction_calls': 0,
        'native_runs': 0, 'test_runs': 0, 'git_commands': 0, 'artifact_acquisitions': 0,
        'remote_ref_writes': 0, 'component_acceptance': None, 'native_acceptance': None,
        'main_publication': None, 'P196': 'UNRESOLVED'}
    raw = encoded(carrier)
    need(len(raw) <= MAX_CARRIER_BYTES, 'Complete uncompressed carrier exceeds hard bound')
    body_row = put('complete-review-carrier.json', raw)
    compressed = gzip.compress(raw, compresslevel=9, mtime=0)
    compressed_row = put('complete-review-carrier.json.gz', compressed)
    frames, transport = frame_transport(raw, compressed, pin(self_row))
    frames_row = put('stdout-frames.txt', frames)
    guard_inputs()
    exact(canonical_snapshot(), CANONICAL_BEFORE, 'canonical guards immediately before emission')
    put('receipt.prepared.json', encoded({
        'schema': 'p196.actual-restored-source-review-carrier.receipt.v1',
        'status': 'COMPLETE_CARRIER_PREPARED_STDOUT_EMISSION_PENDING', 'executed': True,
        'carrier': body_row, 'compressed': compressed_row, 'frames': frames_row,
        'transport': transport, 'canonical_guards_unchanged': True,
        'complete_records': len(RECORDS), 'unique_body_count': len(BODIES),
        'component_acceptance': None, 'native_acceptance': None, 'main_publication': None}))
    view = memoryview(frames)
    while view:
        count = os.write(1, view[:65536])
        need(count > 0, 'Original stdout made no progress')
        view = view[count:]
    guard_inputs()
    exact(canonical_snapshot(), CANONICAL_BEFORE, 'canonical guards after emission')
    put('receipt.json', encoded({
        'schema': 'p196.actual-restored-source-review-carrier.receipt.v1',
        'status': 'COMPLETE_REVIEW_CARRIER_EMITTED_NOT_ACCEPTED', 'executed': True,
        'source': pin(self_row), 'request': request_row,
        'carrier': body_row, 'compressed': compressed_row, 'frames': frames_row,
        'transport': transport, 'stdout_complete': True,
        'complete_records': len(RECORDS), 'unique_body_count': len(BODIES),
        'all_original_collection_files_verified': original['all_collected_files_verified'],
        'all_operational_files_verified': operational['all_component_and_caller_files_verified'],
        'canonical_guards_unchanged': True, 'all_held_inputs_unchanged': True,
        'elapsed_seconds': round(time.monotonic() - STARTED, 6),
        'canonical_writes': 0, 'coordinator_or_preparer_runs': 0, 'transaction_calls': 0,
        'native_runs': 0, 'test_runs': 0, 'artifact_acquisitions': 0, 'git_commands': 0,
        'remote_ref_writes': 0, 'component_acceptance': None, 'native_acceptance': None,
        'main_publication': None, 'P196': 'UNRESOLVED'}))
    return 0

def interrupted(_signum, _frame):
    raise RuntimeError('Bounded review-carrier deadline or interruption')

def hard_stop(_signum, _frame):
    os.write(2, b'P196_REVIEW_CARRIER_CLEANUP_DEADLINE\n')
    os._exit(124)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--request', type=Path, required=True)
    parser.add_argument('--request-sha256', required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    signal.signal(signal.SIGALRM, interrupted)
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    signal.setitimer(signal.ITIMER_REAL, WORK_SECONDS)
    try:
        result = build(args)
        signal.setitimer(signal.ITIMER_REAL, 0)
        return result
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, hard_stop)
        signal.signal(signal.SIGTERM, hard_stop)
        signal.signal(signal.SIGINT, hard_stop)
        signal.setitimer(signal.ITIMER_REAL, CLEANUP_SECONDS)
        failure = {'schema': 'p196.actual-restored-source-review-carrier.failure.v1',
                   'status': 'FAILED_COMPLETE_INPUT_OR_TRANSPORT_NOT_ACCEPTED', 'executed': True,
                   'error_type': type(error).__name__, 'error': str(error),
                   'traceback': traceback.format_exc(), 'input_files_held': len(WATCHED),
                   'complete_bodies_retained_so_far': len(BODIES),
                   'partial_outputs_preserved': OWNED_OUTPUT is not None,
                   'canonical_writes': 0, 'coordinator_or_preparer_runs': 0,
                   'native_runs': 0, 'artifact_acquisitions': 0, 'git_commands': 0,
                   'component_acceptance': None, 'native_acceptance': None, 'main_publication': None}
        if OWNED_OUTPUT is not None:
            try:
                put('failure.json', encoded(failure))
            except BaseException as retention_error:
                failure['failure_receipt_error'] = {
                    'type': type(retention_error).__name__, 'message': str(retention_error)[:1024]}
        message = {'status': failure['status'], 'error_type': failure['error_type'],
                   'error': str(error)[:2048], 'output': str(OUT),
                   'failure_receipt_error': failure.get('failure_receipt_error')}
        os.write(2, encoded(message))
        signal.setitimer(signal.ITIMER_REAL, 0)
        return 1

if __name__ == '__main__':
    raise SystemExit(main())
