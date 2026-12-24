#!/usr/bin/env python3
"""Retain actual isolated outcomes, new target bytes and exact small controls."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil


def copy_file(source, destination):
    if not source.is_file() or source.is_symlink():
        return
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.exists():
        raise ValueError('Existing retained output is immutable')
    shutil.copyfile(source, destination)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--destination', type=Path, required=True)
    parser.add_argument('--receipts', type=Path, required=True)
    args = parser.parse_args()
    if args.destination.exists() or any(p.is_symlink() for p in [args.destination, *args.destination.parents]):
        raise ValueError('Fresh ordinary retained-output directory required')
    args.destination.mkdir(parents=True)
    for directory, target in [(args.output/'evidence', args.destination/'evidence'),
                              (args.receipts, args.destination/'ci-receipts')]:
        if directory.is_dir() and not directory.is_symlink():
            for path in sorted(directory.rglob('*')):
                copy_file(path, target/path.relative_to(directory))
    for name in ['gate-result.json', 'ImportedAudit.lean']:
        copy_file(args.output/name, args.destination/name)
    prefix = Path('work/P196/Direct196Nongrowth/ZeroOneZeroPairs/CanonicalConsumers')
    for suffix in ['.lean', '.olean', '.ilean', '.trace']:
        copy_file(args.output/prefix.with_suffix(suffix), args.destination/prefix.with_suffix(suffix))
    if args.packet.is_dir():
        for path in sorted(args.packet.rglob('*')):
            relative = path.relative_to(args.packet)
            is_part = relative.parts[0] == 'accepted-inputs.parts' and path.suffix == '.bin'
            if path.is_file() and path.name != 'accepted-inputs.zip' and not is_part:
                copy_file(path, args.destination/'controls/packet'/path.relative_to(args.packet))
    workflow = args.packet.absolute().parents[2]/'.github/workflows/serotine20-canonical-consumers-64287e59-ci.yml'
    copy_file(workflow, args.destination/'controls/workflow.yml.txt')
    runtime_evidence = Path('/workspace/scratch/ffba608bf883/native_runtime/export_evidence')
    runtime_metadata = {}
    for name in ['export_receipt.json', 'runtime_manifest.json', 'job_outcomes.json']:
        target = args.destination/'accepted-runtime-provenance'/name
        copy_file(runtime_evidence/name, target)
        runtime_metadata[name] = ({'sha256':hashlib.sha256(target.read_bytes()).hexdigest(),
                                  'bytes':target.stat().st_size} if target.is_file() else None)
    result = {
        'scope': 'One exact CanonicalConsumers target. No dependency rebuild or repository-wide acceptance.',
        'commit': os.environ.get('GITHUB_SHA'), 'run_id': os.environ.get('GITHUB_RUN_ID'),
        'run_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
        'outcomes': {name: os.environ.get(name, 'not_started') for name in
                     ['TRANSPORT_OUTCOME','SCOPE_OUTCOME','DATA_OUTCOME','REPAIR_OUTCOME','DOWNLOAD_OUTCOME','RUNTIME_OUTCOME','GATE_OUTCOME']},
        'dependency_bytes': 'Exact accepted-inputs.zip is reconstructed from immutable committed parts; the ordered part manifest, full archive digest and destination map are preserved in controls. The transport receipt records actual reconstruction.',
        'runtime_bytes': 'Existing exact artifact17786433755; available original export metadata is retained under accepted-runtime-provenance. Actual per-step outcomes and runtime.log preserve incomplete hydration.',
        'accepted_runtime_metadata': runtime_metadata,
        'new_mathematical_acceptance': 'Only an actual evidence/ACCEPTED.json from the designated native gate can establish acceptance.'}
    (args.destination/'job-outcomes.json').write_text(json.dumps(result, indent=2)+'\n')
    for name in ['gate-result.json','evidence/ACCEPTED.json','job-outcomes.json']:
        path = args.destination/name
        if path.is_file():
            print('EVIDENCE_SHA256', hashlib.sha256(path.read_bytes()).hexdigest(), name)


if __name__ == '__main__':
    main()
