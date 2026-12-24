#!/usr/bin/env python3
"""Compare relocated generators with existing Lean source; no Lean execution."""
import argparse
import ast
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
PKG = Path(__file__).resolve().parent
ROOT = next((p for p in PKG.parents
             if (p / 'lean/lean-toolchain').is_file()
             and (p / 'tools/verify.py').is_file()), None)
if ROOT is None:
    raise FileNotFoundError(f'Repository root not found from {__file__}')
OUT = None
sys.path.insert(0, str(PKG))
from absref import code

def identity(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data),
            'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def lean_list(source, name):
    matches = re.findall(r'^def ' + re.escape(name) + r' : List .*? := (\[.*\])$', source, re.M)
    assert len(matches) == 1, (name, len(matches))
    value = ast.literal_eval(matches[0])
    assert isinstance(value, list)
    return value

def run_generator(name, args, expected, output):
    command = [sys.executable, str(PKG / name), *map(str, args), str(output)]
    process = subprocess.run(command, cwd='/', env={**os.environ, 'PYTHONDONTWRITEBYTECODE': '1'},
                             capture_output=True, text=True, timeout=60)
    log = OUT / (name.removesuffix('.py') + '.stdout.log')
    log.write_text(process.stdout + process.stderr)
    result = {'command': command, 'cwd': '/', 'returncode': process.returncode,
              'log': identity(log), 'expected': identity(expected),
              'generated': identity(output) if output.exists() else None,
              'byte_identical': process.returncode == 0 and output.read_bytes() == expected.read_bytes()}
    return result

def main():
    global OUT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir', type=Path, required=True,
                        help='External directory for reconstructed inputs, generated files and receipts.')
    args = parser.parse_args()
    OUT = args.output_dir.resolve()
    if OUT == ROOT or ROOT in OUT.parents:
        parser.error('--output-dir must be outside the source checkout')
    OUT.mkdir(parents=True, exist_ok=True)
    expected_realized = ROOT / 'lean/P196/Obstructions/PrefixMethods/WidthSevenCycle/Realized.lean'
    text = expected_realized.read_text()
    words = lean_list(text, 'wordsB')
    carries = lean_list(text, 'carriesB')
    back = lean_list(text, 'backBData')
    assert len(words) == len(carries) == 76
    actual = [2 * code(words[i]) + carries[i] for i in range(74, -1, -1)]
    assert len(back) == 138 and back[:75] == actual
    abstract = back[75:]
    assert len(abstract) == 63
    # Exactly the fields consumed by gen_lean_realized.py. Original unused BFS
    # metadata is deliberately not reconstructed or represented as recovered.
    entry = OUT / 'entry_w5_consumed_fields.tsv'
    with entry.open('w', newline='') as stream:
        writer = csv.DictWriter(stream, fieldnames=['p0_code', 'packed_entry'],
                                delimiter='\t', lineterminator='\n')
        writer.writeheader()
        writer.writerow({'p0_code': code(words[0]),
                         'packed_entry': ','.join(map(str, abstract))})
    realized = run_generator('gen_lean_realized.py', [entry], expected_realized,
                             OUT / 'Realized.regenerated.lean')
    realized['reconstructed_input'] = identity(entry)
    realized['input_derivation'] = {
        'source': identity(expected_realized), 'actual_edge_count': 75,
        'abstract_edge_count': 63, 'total_backBData_count': 138,
        'actual_prefix_matches_retained_words_and_carries': True,
        'consumed_columns': ['p0_code', 'packed_entry'],
        'p0_code': code(words[0]),
        'limitation': 'Only consumed input fields were reconstructed. This is not a byte recovery of the original six-column TSV and does not recompute BFS metadata.'}

    entry_k7 = PKG / 'results/entry_k7.tsv'
    rows = list(csv.DictReader(entry_k7.open(), delimiter='\t'))
    labels = [int(row['label'][1:]) for row in rows]
    assert len(labels) == 34 and len(set(labels)) == 34
    assert all(100 <= p <= 999 for p in labels[:13])
    assert all(1000 <= p <= 9999 and p != 4456 for p in labels[13:33])
    assert labels[-1] == 4456
    # run_all.sh writes targets in three + top20 + [4456] order. Retained entry
    # rows preserve that order; use its 20 four-digit target labels directly.
    top20 = OUT / 'top20_from_retained_entry_rows.txt'
    top20.write_text('\n'.join(map(str, labels[13:33])) + '\n')
    prefixes = run_generator('gen_lean_prefixes.py', [entry_k7, top20],
                              ROOT / 'lean/P196/Obstructions/PrefixMethods/WidthSevenCycle/PrefixesK7.lean',
                              OUT / 'PrefixesK7.regenerated.lean')
    prefixes['retained_entry_input'] = identity(entry_k7)
    prefixes['reconstructed_top20_input'] = identity(top20)
    prefixes['input_derivation'] = {
        'retained_target_count': 34, 'three_digit_count': 13, 'top20_count': 20,
        'named_final_target': 4456,
        'method': 'Use the retained TSV row order matching run_all.sh three + top20 + [4456]. No forward scan or BFS was rerun.'}

    report = {
        'schema_version': 1,
        'scope': 'Relocated generator/source correspondence regression; no Lean compilation or mathematical acceptance.',
        'checkout_commit': (subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
                            if (ROOT / '.git').exists() else None),
        'reproduction_command': [sys.executable, str(Path(__file__).resolve()), '--output-dir', str(OUT)],
        'worktree_has_changes': (bool(subprocess.check_output(['git', 'status', '--porcelain'], cwd=ROOT))
                                 if (ROOT / '.git').exists() else None),
        'script': identity(Path(__file__)),
        'inputs': [identity(PKG / p) for p in ['Realized.lean.in', 'gen_lean_realized.py', 'gen_lean_prefixes.py', 'absref.py']],
        'realized': realized, 'prefixes_k7': prefixes,
        'all_byte_comparisons_passed': realized['byte_identical'] and prefixes['byte_identical'],
        'lean_commands_run': 0,
        'repository_files_written': []}
    report_path = OUT / 'cycle_anatomy_generator_regression.json'
    report_path.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'report': str(report_path), 'realized': realized['byte_identical'],
                      'prefixes_k7': prefixes['byte_identical'],
                      'realized_sha256': realized['expected']['sha256'],
                      'prefixes_sha256': prefixes['expected']['sha256']}, indent=2))
    return 0 if report['all_byte_comparisons_passed'] else 1

if __name__ == '__main__':
    raise SystemExit(main())
