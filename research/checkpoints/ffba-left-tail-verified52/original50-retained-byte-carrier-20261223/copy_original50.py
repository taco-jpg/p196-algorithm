#!/usr/bin/env python3
"""Restore exact original50 accepted bytes offline; no proof execution or network."""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import os
import stat
import sys
import zipfile
sys.dont_write_bytecode = True
BLOCK = 1024 * 1024
SPEC_SHA = "57c1b34a317e35c9388ece49c9cba6697555638a90f07c0ad3ec9d0cb9e25e5e"
CORE_SHA = "4d286d3013aa950c3b2a2e217248abc7c050cf6c0533a47100cfc328ff19d6bd"
REQUEST_SHA = "6a554540bcd934a5087cb0c589a26c8b1bdb74e81142e6625ba4b21e658eeb09"
PAIR_COUNT = 50
INPUT_BYTES = 57389511
MAX_MEMBER = 64 * 1024 * 1024
MAX_ARCHIVE = 64 * 1024 * 1024
MAX_EXPANDED = 128 * 1024 * 1024

def require(test, message):
    if not test:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode("utf-8")

def file_sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(BLOCK), b""):
            h.update(block)
    return h.hexdigest()

def canonical_local(value, exists=True):
    require(isinstance(value, str) and os.path.isabs(value) and
            os.path.normpath(value) == value, "Local path must be absolute and canonical")
    path = Path(value)
    require(path.anchor == "/", "Local path must use one POSIX root")
    for part in (path, *path.parents):
        require(not part.is_symlink(), "Symlink local path")
    if exists:
        require(path.exists(), "Input is absent")
    return path

def member_name(name):
    require(isinstance(name, str) and name and "\x00" not in name and
            "\\" not in name, "Invalid archive member name")
    body = name[:-1] if name.endswith("/") else name
    path = PurePosixPath(body)
    require(body and not path.is_absolute() and str(path) == body and
            all(p not in ("", ".", "..") for p in path.parts),
            "Noncanonical archive member name")
    return path

def read_pinned_json(path, expected):
    data = path.read_bytes()
    require(sha(data) == expected, "Pinned metadata differs: " + path.name)
    return json.loads(data)


def verify_inputs(packet):
    spec = read_pinned_json(packet / 'carrier_spec.json', SPEC_SHA)
    core = read_pinned_json(packet / 'packet/authority/core613.json', CORE_SHA)
    request = read_pinned_json(packet / 'packet/authority/original50_request.json', REQUEST_SHA)
    manifest = read_pinned_json(packet / 'packet/MANIFEST.json', spec['manifest_sha256'])
    require(spec['schema'] == 'p196-original50-local-copy-spec/v1', 'Spec schema')
    require(manifest['schema'] == 'p196-original50-carrier-manifest/v1', 'Manifest schema')
    require(core['accepted_count'] == len(core['pairs']) == 613, 'Historical authority count')
    requested = {r['module']: r for r in request['required_original_pairs']}
    rows = manifest['pairs']
    require(len(requested) == len(rows) == spec['pair_count'] == PAIR_COUNT, 'Pair count')
    require(len({r['module'] for r in rows}) == PAIR_COUNT, 'Duplicate selected module')
    require({r['module'] for r in rows} == set(requested), 'Request selection')
    for row in rows:
        require(1 <= row['ordinal'] <= 613, 'Ordinal range')
        old = core['pairs'][row['ordinal'] - 1]
        require(row['ordinal'] == requested[row['module']]['ordinal'], 'Requested ordinal')
        for key in ('module', 'imports', 'source_sha256', 'object_sha256'):
            require(row[key] == old[key] == requested[row['module']][key], 'Accepted tuple')
        for kind, ext in (('source', '.lean'), ('object', '.olean')):
            item = row[kind]
            require(item['carrier_member'] == 'accepted_inputs/' + row['module'].replace('.', '/') + ext,
                    'Canonical module path')
            require(item['sha256'] == row[kind + '_sha256'] and
                    0 < item['bytes'] <= MAX_MEMBER and item['mode'] == '0444', 'Member identity')
    require(sum(r[k]['bytes'] for r in rows for k in ('source', 'object')) == INPUT_BYTES,
            'Selected byte total')
    require(spec['input_bytes'] == INPUT_BYTES and spec['canonical_file_count'] == 100,
            'Spec selection total')
    a = spec['archive']
    require(0 < a['bytes'] <= MAX_ARCHIVE and a['expanded_bytes'] <= MAX_EXPANDED, 'Archive caps')
    require(a['member_count'] == len(spec['archive_members']) == 107, 'Archive member count')
    require(sum(p['bytes'] for p in spec['parts']) == a['bytes'], 'Part byte total')
    for i, part in enumerate(spec['parts']):
        require(part['path'] == 'parts/original50.zip.part%03d' % i and
                0 < part['bytes'] <= 256 * 1024, 'Part sequence/size')
        canonical_local(str(packet / part['path']))
    return spec, rows


def copy50(packet, work):
    receipt = {
        'schema': 'p196-original50-offline-copy-receipt/v1', 'status': 'IN_PROGRESS',
        'historical_copy_authority_count': 613, 'historical_copy_core_sha256': CORE_SHA,
        'request_sha256': REQUEST_SHA, 'spec_sha256': SPEC_SHA,
        'compiler_calls': 0, 'checker_calls': 0, 'accepted_replays': 0,
        'original_intake_calls': 0, 'acceptance_assessments': 0, 'network_calls': 0,
        'original_evidence_mutations': 0, 'new_acceptance_claim': False,
        'ready_for_new_proof_gate': False, 'copied_pairs': 0, 'selected_bytes': 0,
        'new_job': {k: os.environ.get(k) for k in
                    ('GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT', 'GITHUB_SHA', 'GITHUB_REF_NAME')},
    }
    copied = []
    code = 2
    try:
        spec, rows = verify_inputs(packet)
        expected = spec['archive']
        archive_path = work / expected['filename']
        require(archive_path.name == expected['filename'], 'Archive basename')
        with archive_path.open('xb') as out:
            for part in spec['parts']:
                data = (packet / part['path']).read_bytes()
                require(len(data) == part['bytes'] and sha(data) == part['sha256'], 'Carrier part')
                git_hash = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
                require(git_hash == part['git_blob'], 'Carrier Git blob')
                out.write(data)
        require(archive_path.stat().st_size == expected['bytes'] and
                file_sha(archive_path) == expected['sha256'], 'Assembled carrier')
        archive_path.chmod(0o444)
        receipt.update({'carrier_sha256': expected['sha256'], 'carrier_bytes': expected['bytes']})
        wanted = {m['path']: m for m in spec['archive_members']}
        require(len(wanted) == 107, 'Duplicate expected member')
        total = 0
        with zipfile.ZipFile(archive_path) as archive:
            infos = archive.infolist()
            require(len(infos) == len(wanted), 'Actual member count')
            names = {}
            expanded = 0
            for info in infos:
                member_name(info.filename)
                require(info.filename not in names and info.filename in wanted,
                        'Unexpected or duplicate member')
                require(not info.is_dir() and not (info.flag_bits & 1), 'Directory/encrypted member')
                mode = info.external_attr >> 16
                require(stat.S_IFMT(mode) == stat.S_IFREG and stat.S_IMODE(mode) == 0o444,
                        'Member type/mode')
                item = wanted[info.filename]
                require(info.file_size == item['bytes'] and info.file_size <= MAX_MEMBER,
                        'Member size')
                expanded += info.file_size
                require(expanded <= MAX_EXPANDED, 'Expanded byte cap')
                require(sha(archive.read(info)) == item['sha256'], 'Member hash')
                names[info.filename] = info
            require(expanded == expected['expanded_bytes'], 'Expanded total')
            for row in rows:
                record = {k: row[k] for k in ('ordinal', 'module', 'imports')}
                for kind, ext in (('source', '.lean'), ('object', '.olean')):
                    item = row[kind]
                    data = archive.read(names[item['carrier_member']])
                    require(len(data) == item['bytes'] and sha(data) == item['sha256'],
                            'Selected accepted bytes')
                    rel = row['module'].replace('.', '/') + ext
                    destination = work / 'lean' / rel
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    with destination.open('xb') as out:
                        out.write(data)
                    destination.chmod(0o444)
                    require(file_sha(destination) == item['sha256'], 'Written accepted bytes')
                    total += len(data)
                    require(total <= INPUT_BYTES, 'Selected byte cap')
                    record[kind] = {'relative': rel, 'member': item['carrier_member'],
                                    'bytes': len(data), 'sha256': item['sha256'], 'mode': '0444'}
                copied.append(record)
                receipt.update({'copied_pairs': len(copied), 'selected_bytes': total})
        require(len(copied) == PAIR_COUNT and total == INPUT_BYTES, 'Incomplete copy')
        require(file_sha(archive_path) == expected['sha256'], 'Carrier changed during copy')
        members = encoded(copied)
        (work / 'selected50_members.json').write_bytes(members)
        receipt.update({'status': 'PASS_BYTE_COPY_50_ONLY', 'copied_source_files': 50,
                        'copied_object_files': 50, 'selected50_manifest_sha256': sha(members),
                        'accepted_authority_reused_without_reassessment': True,
                        'copy227_provider_unchanged': True})
        code = 0
    except BaseException as error:
        detail = {'type': type(error).__name__}
        if isinstance(error, ValueError):
            detail['detail'] = str(error)
        elif isinstance(error, OSError):
            detail['errno'] = error.errno
        receipt.update({'status': 'FAILED_COPY_PARTIAL_EVIDENCE_RETAINED', 'error': detail})
    finally:
        (work / 'copy50_receipt.json').write_bytes(encoded(receipt))
        print(json.dumps(receipt, sort_keys=True), flush=True)
    return code


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--work', required=True)
    args = parser.parse_args()
    packet = canonical_local(str(Path(__file__).absolute().parent))
    work = canonical_local(args.work, exists=False)
    require(not work.exists() and work.parent.is_dir(), 'Work directory must be fresh')
    require(work != packet and packet not in work.parents and work not in packet.parents,
            'Work and input packet must be disjoint')
    work.mkdir(mode=0o700)
    return copy50(packet, work)


if __name__ == '__main__':
    raise SystemExit(main())

