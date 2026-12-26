#!/usr/bin/env python3
"""Package already-restored accepted bytes; never run Lean or its checker."""
from pathlib import Path
import hashlib
import json
import os
import stat
import zipfile

ROOT = Path('/workspace/scratch/ffba608bf883/recovery')
OUT = ROOT / 'original50_carrier'
ZIP_NAME = 'P196_Original50_Restored_Bytes_2026-12-23.zip'
CORE_SHA = '4d286d3013aa950c3b2a2e217248abc7c050cf6c0533a47100cfc328ff19d6bd'
REQUEST_SHA = '6a554540bcd934a5087cb0c589a26c8b1bdb74e81142e6625ba4b21e658eeb09'
PART_BYTES = 256 * 1024


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2) + '\n').encode()


def main():
    assert not OUT.exists(), 'Carrier output must be fresh'
    OUT.mkdir(mode=0o700)
    (OUT / 'parts').mkdir()
    summary_bytes = (ROOT / 'reports/original50_complete_summary.json').read_bytes()
    summary = json.loads(summary_bytes)
    core_bytes = (ROOT / 'core613.json').read_bytes()
    request_bytes = (ROOT / 'original50_request.json').read_bytes()
    assert sha(core_bytes) == CORE_SHA and sha(request_bytes) == REQUEST_SHA
    assert summary['pair_count'] == 50 and summary['file_count'] == 100
    contents = {}
    manifest_pairs = []
    for row in sorted(summary['pairs'], key=lambda x: x['ordinal']):
        entry = {k: row[k] for k in ('ordinal', 'module', 'imports', 'source_sha256', 'object_sha256')}
        for kind in ('source', 'object'):
            old = row[kind]
            data = Path(old['path']).read_bytes()
            assert sha(data) == old['sha256'] and len(data) == old['bytes']
            assert stat.S_IMODE(Path(old['path']).stat().st_mode) == 0o444
            member = old['carrier_member']
            assert member not in contents
            contents[member] = data
            entry[kind] = {k: old[k] for k in ('carrier_member', 'sha256', 'bytes', 'mode', 'origins')}
        manifest_pairs.append(entry)
    manifest = {
        'schema': 'p196-original50-carrier-manifest/v1',
        'status': 'EXISTING_ACCEPTED_BYTES_ONLY',
        'current_authority': summary['current_authority'],
        'request': summary['request'],
        'pair_count': 50, 'file_count': 100,
        'source_bytes': summary['source_bytes'],
        'object_bytes': summary['object_bytes'],
        'total_input_bytes': summary['total_input_bytes'],
        'pairs': manifest_pairs,
        'compiler_calls': 0, 'checker_calls': 0, 'accepted_replays': 0,
        'new_acceptance_claim': False,
    }
    manifest_bytes = encoded(manifest)
    contents['MANIFEST.json'] = manifest_bytes
    contents['authority/core613.json'] = core_bytes
    contents['authority/original50_request.json'] = request_bytes
    public_archives = []
    indexes = []
    for a in summary['archives']:
        item = {k: v for k, v in a.items() if k != 'report_path'}
        item['whole_zip_hash_status'] = (
            'NEWLY_OBSERVED_RETAINED_LIBRARY_BYTES'
            if item['filename'] in ('P196_Heads_Verified_2026-12-23.zip',
                                     'P196_Original40_and_B17_Verified_2026-12-23.zip')
            else 'MATCHED_RETAINED_CUSTODY_PIN')
        public_archives.append(item)
        report_bytes = Path(a['report_path']).read_bytes()
        assert sha(report_bytes) == a['report_sha256']
        report = json.loads(report_bytes)
        indexes.append({'archive_sha256': a['sha256'], 'filename': a['filename'],
                        'members': report['members']})
    contents['provenance/archive_custody.json'] = encoded(public_archives)
    contents['provenance/archive_member_indexes.json'] = encoded(indexes)
    compact = {k: v for k, v in summary.items() if k not in ('archives', 'pairs')}
    compact['original_summary_sha256'] = sha(summary_bytes)
    compact['original_summary_bytes'] = len(summary_bytes)
    contents['provenance/restoration_summary.json'] = encoded(compact)
    contents['README.md'] = (
        '# Original50 retained accepted bytes\n\n'
        'This carrier contains exactly 50 existing accepted source/object pairs '
        'selected by request 186ba0f and matched literally to accepted core613. '
        'It is byte restoration, not proof execution or a new acceptance.\n\n'
        'The 100 canonical files total 57,389,511 bytes. Each manifest entry '
        'retains its original Library archive ID, version, ZIP hash, member path, '
        'member hash and length. Metadata distinguishes newly observed whole-ZIP '
        'hashes from prior custody pins. No signed URL, token or credential is included.\n\n'
        'No Lean compiler, official checker, original intake, or accepted proof '
        'replay was invoked. Local memory guards were not changed. Root remains '
        'the sole owner of future native execution and acceptance.\n\n'
        'The existing original38 copy227 provider remains unchanged. A future '
        'target must independently bind its complete import closure; these '
        '50 pairs alone are not a claim that any physical wrapper is ready.\n'
    ).encode()
    zip_path = OUT / ZIP_NAME
    with zipfile.ZipFile(zip_path, 'x', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name, data in sorted(contents.items()):
            info = zipfile.ZipInfo(name, date_time=(2026, 12, 23, 0, 0, 0))
            info.create_system = 3
            info.external_attr = (stat.S_IFREG | 0o444) << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(info, data, compresslevel=9)
    with zipfile.ZipFile(zip_path) as z:
        assert len(z.infolist()) == len(contents) == 107
        assert len(set(z.namelist())) == len(contents)
        assert set(z.namelist()) == set(contents)
        for info in z.infolist():
            assert not info.is_dir() and not (info.flag_bits & 1)
            assert stat.S_IMODE(info.external_attr >> 16) == 0o444
            assert z.read(info.filename) == contents[info.filename]
    archive_bytes = zip_path.read_bytes()
    parts = []
    for number, start in enumerate(range(0, len(archive_bytes), PART_BYTES)):
        data = archive_bytes[start:start + PART_BYTES]
        name = 'parts/original50.zip.part%03d' % number
        path = OUT / name
        path.write_bytes(data)
        os.chmod(path, 0o444)
        parts.append({'path': name, 'bytes': len(data), 'sha256': sha(data), 'git_blob': git_blob(data)})
    assert b''.join((OUT / p['path']).read_bytes() for p in parts) == archive_bytes
    metadata = []
    for name, data in sorted(contents.items()):
        if not name.startswith('accepted_inputs/'):
            path = OUT / 'packet' / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            metadata.append({'path': 'packet/' + name, 'bytes': len(data), 'sha256': sha(data), 'git_blob': git_blob(data)})
    spec = {
        'schema': 'p196-original50-local-copy-spec/v1',
        'accepted_count': 613,
        'core613_sha256': CORE_SHA,
        'request_sha256': REQUEST_SHA,
        'manifest_sha256': sha(manifest_bytes),
        'archive': {'filename': ZIP_NAME, 'bytes': len(archive_bytes), 'sha256': sha(archive_bytes),
                    'member_count': len(contents), 'expanded_bytes': sum(map(len, contents.values()))},
        'pair_count': 50, 'canonical_file_count': 100,
        'input_bytes': summary['total_input_bytes'],
        'parts': parts,
        'archive_members': [{'path': name, 'bytes': len(data), 'sha256': sha(data)} for name, data in sorted(contents.items())],
        'metadata_files': metadata,
        'transport': 'Git checkout of exact binary parts; offline assembly and copy only',
        'new_acceptance_claim': False,
    }
    spec_bytes = encoded(spec)
    (OUT / 'carrier_spec.json').write_bytes(spec_bytes)
    (OUT / 'build_receipt.json').write_bytes(encoded({
        'status': 'PASS_EXACT_CARRIER_ROUNDTRIP',
        'archive': spec['archive'], 'parts': len(parts),
        'pairs': 50, 'canonical_files': 100, 'input_bytes': summary['total_input_bytes'],
        'carrier_spec_sha256': sha(spec_bytes), 'carrier_spec_bytes': len(spec_bytes),
        'compiler_calls': 0, 'checker_calls': 0, 'accepted_replays': 0,
        'source_archive_mutations': 0,
    }))
    os.chmod(zip_path, 0o444)
    print(json.dumps(json.loads((OUT / 'build_receipt.json').read_text()), indent=2))


if __name__ == '__main__':
    main()
