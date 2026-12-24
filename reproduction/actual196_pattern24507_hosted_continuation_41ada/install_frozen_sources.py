#!/usr/bin/env python3
"""Install the already published source bytes; never compile or replace different bytes."""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/scratch/41adaf5a294f')
MANIFEST_SHA = 'd49ec5afe011180495f34fb0c98995cacb00772cfda3cfee23b58b2517dc99b8'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    need(__debug__, 'Python optimization is forbidden')
    parser = argparse.ArgumentParser()
    parser.add_argument('--source-archive', type=Path, required=True)
    args = parser.parse_args()
    original = args.source_archive / 'generation_manifest.original.json.snapshot'
    raw = original.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == MANIFEST_SHA, 'Frozen source manifest differs')
    manifest = json.loads(raw)
    need(len(manifest['modules']) == 227 and manifest['owned_instances'] == 1808,
         'Frozen source scope differs')
    output = ROOT / 'post_v13_environment_delta/pattern24507_instances'
    need((output / 'manifest.json').read_bytes() == raw, 'Restored source manifest differs')
    checked = []
    for index, row in enumerate(manifest['modules']):
        short = 'Core' if index == 0 else 'Part' + str(index - 1).zfill(3)
        archived = (args.source_archive / 'Core.lean.txt' if index == 0 else
                    args.source_archive / 'draft_sources/Pattern24507Instances' / (short + '.lean.txt'))
        data = archived.read_bytes()
        need(len(data) == row['bytes'] and hashlib.sha256(data).hexdigest() == row['sha256'],
             'Frozen source bytes differ: ' + short)
        need(hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() ==
             row['git_blob'], 'Frozen source Git identity differs')
        expected = ('post_v13_defect_delta/local_lean/P196/FoldedDFAMonitor/'
                    'Native22Refutation/Pattern24507Instances/' + short + '.lean')
        need(row['path'] == expected, 'Unexpected destination')
        target = ROOT / expected
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists():
            need(target.read_bytes() == data, 'Never replace different source bytes')
            action = 'reused-identical'
        else:
            with target.open('xb') as handle:
                handle.write(data)
            action = 'installed-exact-source'
        checked.append({'module': row['module'], 'sha256': row['sha256'], 'action': action})
    receipt = output / 'hosted_frozen_source_installation.json'
    need(not receipt.exists(), 'Preserve the first installation receipt')
    receipt.write_text(json.dumps({'status': 'PASS_EXACT_227_SOURCE_BYTES',
                                  'manifest_sha256': MANIFEST_SHA, 'modules': checked,
                                  'Lean_invocations': 0}, indent=2) + '\n')


if __name__ == '__main__':
    main()
