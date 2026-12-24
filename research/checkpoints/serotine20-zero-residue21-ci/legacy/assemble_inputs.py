#!/usr/bin/env python3
"""Reassemble exact accepted data from pinned transport parts; no proof process."""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import re
import stat
import sys

sys.dont_write_bytecode = True
ARCHIVE_SHA256 = 'cedae7158faffb981d91416c7c330d3e6fe53b85cb98b7b35bdaf04c29364282'
ARCHIVE_BYTES = 18990882
PART_BYTES = 375000
MANIFEST_PATH = 'accepted-inputs.parts/manifest.json'
TARGET_MODULE = 'P196.Direct196Nongrowth.ZeroOneZeroPairs.CanonicalConsumers'

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def file_sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()

def blob_id(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()

def relative(name):
    require(isinstance(name, str), 'Path must be text')
    path = PurePosixPath(name)
    require(path.parts and not path.is_absolute() and '..' not in path.parts
            and '\\' not in name and path.as_posix() == name, 'Unsafe transport path')
    return path

def ordinary(path):
    path = Path(path).absolute()
    require(not any(p.is_symlink() for p in [path, *path.parents]), 'Symlink rejected')
    require(path.is_file() and stat.S_ISREG(path.stat().st_mode), 'Ordinary file required')
    return path

def validate(packet, expected_control):
    """Validate the complete committed packet and every ordered part before writing."""
    packet = Path(packet).absolute()
    require(re.fullmatch(r'[0-9a-f]{64}', expected_control) is not None, 'Invalid control digest')
    control_raw = ordinary(packet/'ci-control.json').read_bytes()
    require(sha(control_raw) == expected_control, 'Exact CI control differs')
    control = json.loads(control_raw)
    require(control['module'] == TARGET_MODULE, 'Unexpected mathematical target')
    require(control['accepted_data_archive_sha256'] == ARCHIVE_SHA256
            and control['accepted_data_archive_bytes'] == ARCHIVE_BYTES, 'Original archive differs')
    require(control['accepted_data_transport'] == {
        'schema':'p196-exact-git-parts-v1', 'manifest_path':MANIFEST_PATH,
        'part_bytes':PART_BYTES, 'part_count':51,
        'assembled_archive_is_committed':False}, 'Transport format differs')
    expected_files = set(control['files']) | {'ci-control.json'}
    expected_dirs = set()
    for name in expected_files:
        expected_dirs.update(p.as_posix() for p in relative(name).parents if p.as_posix() != '.')
    actual_files, actual_dirs = set(), set()
    for path in packet.rglob('*'):
        mode = path.lstat().st_mode
        name = path.relative_to(packet).as_posix()
        if stat.S_ISREG(mode):
            actual_files.add(name)
        elif stat.S_ISDIR(mode):
            actual_dirs.add(name)
        else:
            raise ValueError('Nonordinary packet entry rejected: ' + name)
    require(actual_files == expected_files and actual_dirs == expected_dirs,
            'Exact committed packet file/directory set differs')
    for name, pin in control['files'].items():
        path = ordinary(packet/name)
        require(path.stat().st_size == pin['bytes'] and file_sha(path) == pin['sha256'],
                'Packet bytes differ: ' + name)
    manifest_raw = ordinary(packet/MANIFEST_PATH).read_bytes()
    manifest = json.loads(manifest_raw)
    require(set(manifest) == {'schema','archive_name','archive_sha256','archive_bytes',
                             'part_bytes','part_count','parts'}, 'Unexpected manifest fields')
    require(manifest['schema'] == 'p196-exact-git-parts-v1'
            and manifest['archive_name'] == 'accepted-inputs.zip'
            and manifest['archive_sha256'] == ARCHIVE_SHA256
            and manifest['archive_bytes'] == ARCHIVE_BYTES
            and manifest['part_bytes'] == PART_BYTES
            and manifest['part_count'] == 51 and len(manifest['parts']) == 51,
            'Exact transport manifest binding differs')
    offset, names = 0, []
    for index, part in enumerate(manifest['parts']):
        require(set(part) == {'index','offset','path','bytes','sha256','git_blob'}, 'Unexpected part fields')
        name = 'accepted-inputs.parts/part%03d.bin' % index
        size = min(PART_BYTES, ARCHIVE_BYTES - offset)
        require(part['index'] == index and part['offset'] == offset
                and part['path'] == name and part['bytes'] == size and size > 0,
                'Part ordering, offsets, path or length differ')
        require(re.fullmatch(r'[0-9a-f]{64}', part['sha256']) is not None
                and re.fullmatch(r'[0-9a-f]{40}', part['git_blob']) is not None, 'Invalid part digest')
        require(control['files'].get(name) == {'sha256':part['sha256'],'bytes':size}, 'Part pins differ')
        raw = ordinary(packet/name).read_bytes()
        require(len(raw) == size and sha(raw) == part['sha256'] and blob_id(raw) == part['git_blob'],
                'Part byte or Git blob binding differs')
        names.append(name)
        offset += size
    require(offset == ARCHIVE_BYTES, 'Part total differs')
    require({n for n in actual_files if n.startswith('accepted-inputs.parts/')} == set(names) | {MANIFEST_PATH},
            'Unexpected transport file')
    return control, manifest, sha(manifest_raw)

def assemble(packet, expected_control, output):
    control, manifest, manifest_sha256 = validate(packet, expected_control)
    packet, output = Path(packet).absolute(), Path(output).absolute()
    require(output.name == 'accepted-inputs.zip', 'Fixed reconstructed archive filename required')
    require(output != packet and packet not in output.parents, 'Archive must be outside committed packet')
    require(not any(p.is_symlink() for p in [output, *output.parents]), 'Output symlink rejected')
    require(not output.exists(), 'Existing reconstructed output must be preserved')
    output.parent.mkdir(parents=True, exist_ok=True)
    require(not any(p.is_symlink() for p in [output, *output.parents]), 'Output ancestry changed')
    total, aggregate = 0, hashlib.sha256()
    with output.open('xb') as handle:
        for part in manifest['parts']:
            raw = ordinary(packet/part['path']).read_bytes()
            require(len(raw) == part['bytes'] and sha(raw) == part['sha256']
                    and blob_id(raw) == part['git_blob'], 'Part changed before assembly')
            handle.write(raw)
            aggregate.update(raw)
            total += len(raw)
    require(total == ARCHIVE_BYTES and aggregate.hexdigest() == ARCHIVE_SHA256,
            'Reconstructed full archive differs')
    require(ordinary(output).stat().st_size == ARCHIVE_BYTES and file_sha(output) == ARCHIVE_SHA256,
            'Reconstructed archive readback differs')
    return {'status':'EXACT_ACCEPTED_ARCHIVE_ASSEMBLED', 'ci_control_sha256':expected_control,
            'manifest_sha256':manifest_sha256, 'archive':str(output),
            'archive_sha256':ARCHIVE_SHA256, 'archive_bytes':ARCHIVE_BYTES,
            'part_count':51, 'part_bytes':PART_BYTES, 'native_processes_launched':0,
            'proof_compilations':0, 'proof_replays':0, 'remote_mutations':0}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet', type=Path, required=True)
    parser.add_argument('--expected-control', required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--receipt', type=Path, required=True)
    args = parser.parse_args()
    receipt = args.receipt.absolute()
    require(not receipt.exists() and not any(p.is_symlink() for p in [receipt, *receipt.parents]),
            'Fresh ordinary transport receipt required')
    require(args.packet.absolute() not in receipt.parents, 'Receipt must be outside committed packet')
    try:
        result = assemble(args.packet, args.expected_control, args.output)
        code = 0
    except Exception as error:
        result = {'status':'FAIL', 'error':type(error).__name__ + ': ' + str(error),
                  'native_processes_launched':0,'proof_compilations':0,'proof_replays':0,'remote_mutations':0}
        code = 1
    receipt.parent.mkdir(parents=True, exist_ok=True)
    with receipt.open('x') as handle:
        handle.write(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, sort_keys=True))
    return code

if __name__ == '__main__':
    sys.exit(main())
