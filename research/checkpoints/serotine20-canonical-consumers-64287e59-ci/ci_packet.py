#!/usr/bin/env python3
"""Verify one isolated CI packet; optionally hydrate only its pinned data."""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import os
import subprocess
import sys
import zipfile

sys.dont_write_bytecode = True
MARKER = '__P196_CI_CONTROL_SHA256__'
ALLOWED = ('/workspace/scratch/755d05633518/', '/workspace/scratch/e2a3b61ec171/',
           '/workspace/scratch/873b72e18639/', '/tmp/p196-r20-complete-core-010-run02/',
           '/tmp/p196-r20-canonical-consumers-prepare-02/')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def ordinary(path):
    path = Path(path).absolute()
    require(not any(p.is_symlink() for p in [path, *path.parents]), 'Symlink rejected: ' + str(path))
    require(path.is_file(), 'Ordinary file required: ' + str(path))
    return path


def contained(root, name):
    rel = PurePosixPath(name)
    require(rel.parts and not rel.is_absolute() and '..' not in rel.parts
            and '\\' not in name and rel.as_posix() == name, 'Unsafe relative packet path')
    return ordinary(root/name)


def verify(packet, expected, accepted_archive):
    packet = packet.absolute()
    raw = contained(packet, 'ci-control.json').read_bytes()
    require(sha(raw) == expected, 'Exact CI control differs')
    control = json.loads(raw)
    require(control['module'] == 'P196.Direct196Nongrowth.ZeroOneZeroPairs.CanonicalConsumers', 'Unexpected mathematical target')
    require(not any(p.is_symlink() for p in packet.rglob('*')), 'Packet symlink rejected')
    actual = {p.relative_to(packet).as_posix() for p in packet.rglob('*') if p.is_file()}
    require(actual == set(control['files']) | {'ci-control.json'}, 'Exact packet file set differs')
    for name, pin in control['files'].items():
        path = contained(packet, name)
        require(path.stat().st_size == pin['bytes'] and digest(path) == pin['sha256'], 'Packet bytes differ: ' + name)
    gate = json.loads(contained(packet, 'gate_tools/canonical_consumers_control.json').read_bytes())
    require(digest(packet/'gate_tools/canonical_consumers_control.json') == control['gate_control_sha256'], 'Native gate control differs')
    require(gate['source_sha256'] == control['source_sha256']
            and gate['audit_sha256'] == control['audit_sha256']
            and gate['grouping_sha256'] == control['grouping_sha256']
            and gate['dependencies_sha256'] == control['dependencies_sha256'], 'Native packet pins differ')
    review = json.loads(contained(packet, 'gate-source-review.json').read_bytes())
    require(review['status'] == 'PASS_SOURCE_REVIEW' and review['control_sha256'] == control['gate_control_sha256']
            and review['runner_sha256'] == gate['files']['canonical_consumers_gate.py']['sha256']
            and review['source_sha256'] == control['source_sha256']
            and review['native_processes_launched'] == 0, 'Independent native-gate review differs')
    repo = packet.parents[2]
    workflow = contained(repo, control['workflow_path']).read_bytes()
    require(workflow.count(expected.encode()) == 1, 'Workflow must bind the exact CI control once')
    require(sha(workflow.replace(expected.encode(), MARKER.encode())) == control['workflow_template_sha256'],
            'Workflow structure differs from exact template')
    mapping = json.loads(contained(packet, 'data-map.json').read_bytes())
    require(mapping['native_control_sha256'] == control['gate_control_sha256']
            and mapping['dependency_manifest_sha256'] == control['dependencies_sha256'], 'Data transport binding differs')
    targets = set()
    for entry in mapping['destinations']:
        name = entry['path']; target = Path(name)
        require(target.is_absolute() and target.as_posix() == name and '..' not in target.parts
                and any(name.startswith(prefix) for prefix in ALLOWED), 'Non-data target rejected: ' + name)
        require(name not in targets, 'Duplicate data target'); targets.add(name)
        pin = mapping['blobs'][entry['blob']]
        require(pin['sha256'] == entry['sha256'] and pin['bytes'] == entry['bytes'], 'Data alias pin differs')
    accepted_archive = ordinary(accepted_archive)
    require(accepted_archive.stat().st_size == control['accepted_data_archive_bytes']
            and digest(accepted_archive) == control['accepted_data_archive_sha256'],
            'Exact reconstructed data archive differs')
    with zipfile.ZipFile(accepted_archive) as archive:
        names = [info.filename for info in archive.infolist()]
        require(len(names) == len(set(names)) and set(names) == set(mapping['blobs']), 'Exact data archive member set differs')
        for name, pin in mapping['blobs'].items():
            info = archive.getinfo(name)
            require(info.file_size == pin['bytes'] and not info.is_dir(), 'Data member size/type differs')
            require(sha(archive.read(name)) == pin['sha256'], 'Data member digest differs: ' + name)
    return control, mapping


def scope(packet, control):
    require(os.environ.get('GITHUB_EVENT_NAME') == 'push', 'Only the concrete branch push is permitted')
    require(os.environ.get('GITHUB_REF_NAME') == control['temporary_branch']
            and os.environ.get('GITHUB_REPOSITORY') == control['repository'], 'Unexpected repository or branch')
    repo = packet.absolute().parents[2]
    def git(*args):
        return subprocess.check_output(['git', '-C', str(repo), *args]).decode()
    parents = git('rev-list', '--parents', '-n', '1', 'HEAD').split()
    require(len(parents) == 3 and parents[0] == os.environ.get('GITHUB_SHA'), 'Exactly two recorded parents required')
    require(parents[1] == control['base_parent'] and parents[2] == control['preserved_checkpoint'],
            'Only the frozen main base and exact preserved checkpoint may be parents')
    parts = git('diff', '--name-status', '--no-renames', '-z', parents[1], parents[0], '--').split('\0')[:-1]
    require(len(parts) % 2 == 0, 'Unexpected Git diff shape')
    rows = list(zip(parts[0::2], parts[1::2]))
    expected = {control['packet_path'] + '/' + name for name in control['files']}
    expected |= {control['packet_path'] + '/ci-control.json', control['workflow_path']}
    require({name for _, name in rows} == expected and all(status == 'A' for status, _ in rows),
            'Only exact new packet and unique workflow additions are permitted')
    return {'commit': parents[0], 'parent': parents[1], 'preserved_checkpoint': parents[2], 'exact_addition_scope': True,
            'paths': sorted(expected), 'canonical_verifier_or_active_source_changes': 0}


def hydrate(packet, mapping, accepted_archive):
    require(os.environ.get('GITHUB_ACTIONS') == 'true', 'Data hydration is hosted-runner only')
    created = 0
    with zipfile.ZipFile(ordinary(accepted_archive)) as archive:
        for entry in mapping['destinations']:
            target = Path(entry['path'])
            require(not any(p.is_symlink() for p in [target, *target.parents]), 'Data target symlink rejected')
            if target.exists():
                require(target.is_file() and target.stat().st_size == entry['bytes']
                        and digest(target) == entry['sha256'], 'Existing data differs; never overwrite')
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            raw = archive.read(entry['blob'])
            require(len(raw) == entry['bytes'] and sha(raw) == entry['sha256'], 'Data changed before installation')
            with target.open('xb') as handle:
                handle.write(raw)
            require(digest(target) == entry['sha256'], 'Installed data readback differs')
            created += 1
    return {'status': 'EXACT_ACCEPTED_DATA_HYDRATED', 'destinations': len(mapping['destinations']), 'created': created}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet', type=Path, required=True)
    parser.add_argument('--expected-control', required=True)
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--receipt', type=Path, required=True)
    parser.add_argument('--mode', choices=['inputs', 'scope', 'hydrate'], required=True)
    args = parser.parse_args()
    result = {'native_processes_launched': 0, 'proof_compilations': 0, 'proof_replays': 0, 'mode': args.mode}
    try:
        control, mapping = verify(args.packet, args.expected_control, args.archive)
        result.update(ci_control_sha256=args.expected_control, source_sha256=control['source_sha256'])
        if args.mode == 'scope':
            result.update(scope(args.packet, control))
        elif args.mode == 'hydrate':
            result.update(hydrate(args.packet, mapping, args.archive))
        result['status'] = {'inputs':'INPUTS_ONLY_PASS', 'scope':'EXACT_SCOPE_PASS', 'hydrate':'EXACT_ACCEPTED_DATA_HYDRATED'}[args.mode]
        code = 0
    except Exception as error:
        result.update(status='FAIL', error=type(error).__name__ + ': ' + str(error)); code = 1
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    require(not args.receipt.exists(), 'Existing receipt must be preserved')
    args.receipt.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, sort_keys=True))
    return code


if __name__ == '__main__':
    sys.exit(main())
