#!/usr/bin/env python3
"""Reconstruct the exact source, full3 audits and author report using DATA only."""
import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from data_parser import pin

GENERATED = ['Frontier.lean.inc', 'CopiedHelpers.lean.inc', 'COPIED_HELPERS.json',
             'Selected.lean.inc', 'OneLowTwoBackOddFiveReturn.lean.txt',
             'ImportedAudit.lean.txt', 'ENDPOINTS.json', 'CONSTRUCTION.json',
             'API_MAP.json', 'AUTHOR_CHECKS.json']


def reproduce(root):
    root = root.resolve()
    paths = [p for p in sorted(root.rglob('*')) if p.is_file() and '__pycache__' not in p.parts
             and p.name not in ['SOURCE_PACKET.json', 'REPRODUCTION.json', 'PUBLICATION.json']]
    original = {str(p.relative_to(root)): p.read_bytes() for p in paths}
    with tempfile.TemporaryDirectory(prefix='odd-five-return-data-', dir=root.parent) as tmp:
        target = Path(tmp)
        for name, raw in original.items():
            destination = target / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(raw)
        for script in ['build_source.py', 'check_source.py']:
            subprocess.run([sys.executable, str(target / script), str(target)], check=True,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        for name in GENERATED:
            if (target / name).read_bytes() != original[name]:
                raise AssertionError('Generated body differs: ' + name)
        for name, raw in original.items():
            if (target / name).read_bytes() != raw:
                raise AssertionError('Unexpected input mutation: ' + name)
    report = {
        'schema': 'p196-odd-five-return-data-reproduction-v1',
        'status': 'PASS_EXACT_DATA_REPRODUCTION',
        'source': pin(original['OneLowTwoBackOddFiveReturn.lean.txt']),
        'audit': pin(original['ImportedAudit.lean.txt']),
        'author_report': pin(original['AUTHOR_CHECKS.json']),
        'input_file_count': len(original),
        'generated_files': {name: pin(original[name]) for name in GENERATED},
        'all_input_pins': {name: pin(raw) for name, raw in original.items()},
        'execution': {'actual_python_data_builds': 1, 'actual_python_author_checks': 1,
                      'native_processes': 0, 'old_native': 0, 'provider_original_reads': 0,
                      'binary_reads': 0, 'ref_changes': 0},
    }
    (root / 'REPRODUCTION.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'files': len(original),
                      'source': report['source'], 'audit': report['audit']}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('root', nargs='?', default='.')
    reproduce(Path(parser.parse_args().root))
