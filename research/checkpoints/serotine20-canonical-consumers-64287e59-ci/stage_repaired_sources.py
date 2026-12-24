#!/usr/bin/env python3
"""Install only the frozen owned-source repair at its fresh declared paths."""
from pathlib import Path
import argparse
import hashlib
import json
from ci_packet import verify, contained, require

REPAIR_ROOT = Path('/tmp/p196-r20-consumer10-lean-repair02')

def stage(packet, expected, archive, dry_run=False):
    control, _ = verify(packet, expected, archive)
    mapping = json.loads(contained(packet, 'repair-staging.json').read_bytes())
    require(mapping['schema'] == 'p196-canonical-consumers-owned-repair-v1', 'Wrong repair schema')
    require(mapping['source_sha256'] == control['source_sha256'], 'Wrong repaired source')
    observed = []
    targets = set()
    for row in mapping['files']:
        target = Path(row['destination'])
        require(target.is_absolute() and '..' not in target.parts
                and target.is_relative_to(REPAIR_ROOT), 'Repair must stay in its own fresh directory')
        require(str(target) not in targets, 'Duplicate repair destination')
        targets.add(str(target))
        require(not any(p.is_symlink() for p in [target, *target.parents]), 'Repair symlink rejected')
        source = contained(packet, row['packet_path'])
        raw = source.read_bytes()
        require(len(raw) == row['bytes'] and hashlib.sha256(raw).hexdigest() == row['sha256'], 'Repair bytes differ')
        require(control['files'][row['packet_path']]['sha256'] == row['sha256'], 'Repair file is not pinned')
        if target.exists():
            require(target.is_file() and target.read_bytes() == raw, 'Existing repair differs; never overwrite')
        elif not dry_run:
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open('xb') as handle:
                handle.write(raw)
        if not dry_run:
            require(target.read_bytes() == raw, 'Repair installation readback differs')
        observed.append({'path': str(target), 'bytes': len(raw), 'sha256': row['sha256']})
    return {'status': 'OWNED_REPAIR_INPUTS_ONLY_PASS' if dry_run else 'EXACT_OWNED_SOURCE_REPAIR_STAGED',
            'source_sha256': control['source_sha256'], 'files': observed, 'native_processes_launched': 0,
            'accepted_dependency_changes': 0}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet', type=Path, required=True)
    parser.add_argument('--expected-control', required=True)
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--receipt', type=Path, required=True)
    parser.add_argument('--dry-run', action='store_true')
    args = parser.parse_args()
    result = stage(args.packet, args.expected_control, args.archive, args.dry_run)
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    with args.receipt.open('x') as handle:
        json.dump(result, handle, indent=2)
        handle.write('\n')
    print(json.dumps(result, sort_keys=True))

if __name__ == '__main__':
    main()
