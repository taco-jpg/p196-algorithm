#!/usr/bin/env python3
"""Package explicit continuation inputs for parent-owned atomic publication.

No native execution, network request, repository write, or reference mutation.
The workflow is included only after an independently reviewed parent release.
"""
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import tarfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bundle', required=True)
    parser.add_argument('--output', required=True)
    args = parser.parse_args()
    bundle = Path(args.bundle).resolve()
    output = Path(args.output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    profile = json.loads((bundle / 'pins.json').read_text())
    for name, expected in profile['prepared_files'].items():
        data = (bundle / name).read_bytes()
        if {'bytes': len(data), 'sha256': sha(data)} != expected:
            raise ValueError('pinned publication input changed: ' + name)
    if (bundle / 'pins.json.sha256').read_text() != sha((bundle / 'pins.json').read_bytes()) + '  pins.json\n':
        raise ValueError('current profile sidecar digest differs')
    repo_root = 'research/checkpoints/serotine60-native22-19912-19975/hosted_first10'
    names = sorted(profile['prepared_files']) + ['pins.json', 'pins.json.sha256']
    if (bundle / 'independent_review.json').is_file():
        names.append('independent_review.json')
    items = [(bundle / name, repo_root + '/' + name) for name in names]
    review_root = bundle.parent / 'continuation_review'
    for name in ['check_restore.py', 'restore_check.json', 'preflight_exception_check.json',
                 'independent_review.json', 'package_candidate.py']:
        path = review_root / name
        if path.is_file():
            items.append((path, repo_root + '/review_evidence/' + name))
    if not profile['preparation_hold']:
        for name in [profile['held_profile_file'], profile['independent_review']['file']]:
            items.append((bundle / name, repo_root + '/' + name))
        workflow = bundle / 'research-r60-native22-first10.yml'
        expected = (bundle / 'research-r60-native22-first10.yml.example').read_text().replace(
            'REVIEW_REQUIRED_FINAL_PINS_SHA256', sha((bundle / 'pins.json').read_bytes()), 1)
        if workflow.read_text() != expected:
            raise ValueError('released workflow must bind the final profile digest')
        items.append((workflow, '.github/workflows/research-r60-native22-first10.yml'))
    rows = []
    payload = {}
    for local, remote in items:
        if remote in payload:
            raise ValueError('duplicate publication destination')
        data = local.read_bytes()
        payload[remote] = data
        rows.append({'local_file': str(local), 'repository_path': remote,
                     'bytes': len(data), 'sha256': sha(data),
                     'encoding': 'base64' if local.suffix in {'.zip', '.gz'} else 'utf-8'})
    manifest = {'schema': 'p196-r60-first10-continuation-publication-v1',
        'preparation_hold': profile['preparation_hold'],
        'profile_sha256': sha((bundle / 'pins.json').read_bytes()),
        'atomic_publication_required': True,
        'parent_owns_publication_and_launch': True,
        'origin_source_commit': '16d7872e5461ef00363086f5400b3e5aeba31be7',
        'original_actual_artifact_checkpoint': '208a773f6c78371a08f2c5a7f7b162e1bbd7f5c2',
        'remaining_modules': 7, 'remaining_endpoints': 162,
        'prior_accepted_modules_reused': 3, 'prior_endpoints_reused': 28,
        'new_native_processes': 0, 'network_requests': 0,
        'files': rows}
    manifest_bytes = canonical(manifest)
    temporary = output / 'continuation.tar.gz.tmp'
    with temporary.open('wb') as raw:
        with gzip.GzipFile(fileobj=raw, mode='wb', filename='', mtime=0) as gz:
            with tarfile.open(fileobj=gz, mode='w|') as archive:
                for name, data in [('MANIFEST.json', manifest_bytes), *sorted(payload.items())]:
                    info = tarfile.TarInfo(name)
                    info.size = len(data)
                    info.mode = 0o644
                    info.mtime = 0
                    archive.addfile(info, io.BytesIO(data))
    archive_bytes = temporary.read_bytes()
    archive_name = 'first10-continuation-' + sha(archive_bytes) + '.tar.gz'
    archive_path = output / archive_name
    if archive_path.exists():
        if archive_path.read_bytes() != archive_bytes:
            raise ValueError('archive collision')
        temporary.unlink()
    else:
        temporary.rename(archive_path)
    (output / 'publication_manifest.json').write_bytes(manifest_bytes)
    receipt = {'schema': 'p196-r60-continuation-publication-packet-v1',
        'profile_sha256': manifest['profile_sha256'],
        'preparation_hold': profile['preparation_hold'],
        'archive': {'file': str(archive_path), 'bytes': len(archive_bytes), 'sha256': sha(archive_bytes)},
        'manifest': {'file': str(output / 'publication_manifest.json'),
                     'bytes': len(manifest_bytes), 'sha256': sha(manifest_bytes)},
        'file_count': len(rows), 'new_native_processes': 0, 'network_requests': 0,
        'publication_performed': False}
    (output / 'packet_receipt.json').write_bytes(canonical(receipt))
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
