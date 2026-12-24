#!/usr/bin/env python3
"""Release a reviewed held continuation profile; parent coordination is required.

This tool changes only release metadata. It never starts a native process,
accesses the network, publishes files, or changes any proof source or audit.
"""
import argparse
import json
from pathlib import Path
from portable_common import file_sha, pin, require, save_json


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pins', required=True)
    parser.add_argument('--review', required=True)
    parser.add_argument('--coordination-reference', required=True)
    args = parser.parse_args()
    path = Path(args.pins).resolve()
    bundle = path.parent
    old_bytes = path.read_bytes()
    old = json.loads(old_bytes)
    require(old['schema'] == 'p196-r60-portable-first10-continuation-v1' and
            old['preparation_hold'] is True, 'only an unreleased held continuation profile')
    review_path = Path(args.review).resolve()
    review = json.loads(review_path.read_text())
    require(review['status'] == 'PASS_CONTINUATION_STATIC_REVIEW' and
            review['reviewed_pins_sha256'] == file_sha(path) and
            review['native_processes_started'] == 0 and review['network_requests'] == 0,
            'independent review must bind the exact current held profile')
    require(args.coordination_reference.strip(), 'actual parent release coordination reference')
    release = bundle / 'release'
    require(not release.exists(), 'release destination must be new')
    release.mkdir()
    (release / 'held-pins.json').write_bytes(old_bytes)
    (release / 'independent_review.json').write_bytes(review_path.read_bytes())
    updated = dict(old)
    updated['preparation_hold'] = False
    updated['coordination_reference'] = args.coordination_reference
    updated['held_profile_file'] = 'release/held-pins.json'
    updated['held_profile_sha256'] = file_sha(release / 'held-pins.json')
    updated['independent_review'] = {'status': 'PASS_CONTINUATION_STATIC_REVIEW',
        'file': 'release/independent_review.json', **pin(release / 'independent_review.json')}
    save_json(path, updated)
    digest = file_sha(path)
    (bundle / 'pins.json.sha256').write_text(digest + '  pins.json\n')
    example = bundle / 'research-r60-native22-first10.yml.example'
    text = example.read_text()
    require(text.count('REVIEW_REQUIRED_FINAL_PINS_SHA256') == 2, 'fixed workflow pin placeholders')
    text = text.replace('REVIEW_REQUIRED_FINAL_PINS_SHA256', digest, 1)
    (bundle / 'research-r60-native22-first10.yml').write_text(text)
    print(json.dumps({'status': 'RELEASE_METADATA_PREPARED_NO_EXECUTION',
        'held_profile_sha256': updated['held_profile_sha256'], 'released_pins_sha256': digest,
        'native_processes_started': 0, 'network_requests': 0}, indent=2))


if __name__ == '__main__':
    main()
