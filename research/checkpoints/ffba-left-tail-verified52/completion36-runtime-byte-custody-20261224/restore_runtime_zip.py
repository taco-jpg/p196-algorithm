#!/usr/bin/env python3
"""Restore the exact original runtime ZIP from six authenticated opaque parts."""
import argparse
import hashlib
import json
import os
from pathlib import Path

BLOCK = 1024 * 1024

def require(ok, message):
    if not ok:
        raise ValueError(message)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--manifest', required=True)
    ap.add_argument('--manifest-sha256', required=True)
    ap.add_argument('--parts', required=True)
    ap.add_argument('--destination', required=True)
    ap.add_argument('--receipt', required=True)
    args = ap.parse_args()
    manifest_path = Path(args.manifest)
    raw = manifest_path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == args.manifest_sha256, 'Actual adopted manifest differs')
    data = json.loads(raw)
    require(data['schema'] == 'p196-runtime36-byte-parts-manifest/v1', 'Manifest schema differs')
    require(data['status'] == 'PASS_EXACT_ORIGINAL_ZIP_SPLIT_AND_REASSEMBLED_BY_HASH', 'Carrier did not verify exact bytes')
    artifact = data['original']['artifact']
    require(artifact['id'] == 17860608186 and artifact['bytes'] == 560416578, 'Runtime identity differs')
    require(artifact['sha256'] == '52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38', 'Runtime digest differs')
    require(data['part_count'] == len(data['parts']) == 6 and data['part_bytes_limit'] == 100663296, 'Exact part schedule differs')
    require(data['original_filename'] == 'P196_Completion36_Optional_Runtime_51818078399.zip', 'Original filename differs')
    source = Path(args.parts).resolve()
    destination = Path(args.destination)
    partial = destination.with_name(destination.name + '.part')
    receipt = Path(args.receipt)
    require(len({destination.resolve(), partial.resolve(), receipt.resolve()}) == 3, 'Restoration destinations must be distinct')
    require(not destination.exists() and not partial.exists() and not receipt.exists(), 'Fresh restoration destinations required')
    digest = hashlib.sha256()
    total = 0
    observed = []
    with partial.open('xb') as target:
        for index, row in enumerate(data['parts']):
            require(row['index'] == index and row['offset'] == total, 'Part ordering or offset differs')
            require(row['directory'] == 'part%03d' % index, 'Unsafe part directory')
            require(row['filename'] == data['original_filename'] + '.part%03d' % index, 'Unsafe part filename')
            require(row['bytes'] == min(100663296, 560416578 - total), 'Part size differs')
            path = source / row['directory'] / row['filename']
            require(not path.is_symlink() and not path.parent.is_symlink() and path.resolve().is_relative_to(source), 'Part path escapes its directory')
            h = hashlib.sha256()
            size = 0
            with path.open('rb') as part:
                for block in iter(lambda: part.read(BLOCK), b''):
                    size += len(block)
                    require(size <= row['bytes'], 'Part exceeds its pinned size')
                    h.update(block)
                    digest.update(block)
                    target.write(block)
            require(size == row['bytes'] and h.hexdigest() == row['sha256'], 'Part bytes differ')
            total += size
            observed.append({'index': index, 'bytes': size, 'sha256': h.hexdigest()})
        target.flush()
        os.fsync(target.fileno())
    require(total == artifact['bytes'] and digest.hexdigest() == artifact['sha256'], 'Restored original ZIP differs')
    partial.replace(destination)
    report = {'schema': 'p196-runtime36-byte-parts-restoration/v1', 'status': 'PASS_EXACT_ORIGINAL_ZIP_RESTORED',
              'artifact_id': artifact['id'], 'bytes': total, 'sha256': digest.hexdigest(),
              'destination': str(destination), 'manifest_sha256': args.manifest_sha256,
              'parts': observed, 'runtime_zip_member_reads': 0, 'runtime_unpack_calls': 0,
              'proof_or_intake_calls': 0, 'network_calls': 0, 'accepted_count_changed': False}
    receipt.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps(report, sort_keys=True))

if __name__ == '__main__':
    main()
