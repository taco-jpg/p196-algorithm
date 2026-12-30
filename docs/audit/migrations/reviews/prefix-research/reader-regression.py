#!/usr/bin/env python3
"""Exercise relocated research readers against exact mapped source fixtures."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path('/workspace/scratch/0e60c83795ff/p196-algorithm')
PEER = Path('/home/agent/p196-organization-106')
OUT = Path('/workspace/scratch/0e60c83795ff/verification/final-prefix-regression')
FIXTURE = OUT / 'source-fixture'
OUT.mkdir(parents=True, exist_ok=True)
FIXTURE.mkdir(parents=True, exist_ok=True)
pathmap = json.loads(Path('/workspace/scratch/0e60c83795ff/lean-path-map.json').read_text())
modulemap = {old[5:-5].replace('/', '.'): new[5:-5].replace('/', '.') for old, new in pathmap.items()}
checks = []
inputs = []


def ident(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


def copy(source, relative):
    dest = FIXTURE / relative
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, dest)
    inputs.append({'source': ident(source), 'fixture': str(dest.relative_to(FIXTURE))})


def run(label, command, *, expected=0, cwd=Path('/'), contains=()):
    started = time.monotonic()
    result = subprocess.run(list(map(str, command)), cwd=cwd,
                            env={**os.environ, 'PYTHONDONTWRITEBYTECODE': '1'},
                            text=True, capture_output=True, timeout=60)
    ok = result.returncode == expected if expected is not None else result.returncode != 0
    ok = ok and all(token in result.stdout + result.stderr for token in contains)
    checks.append({'label': label, 'command': list(map(str, command)), 'cwd': str(cwd),
                   'returncode': result.returncode, 'seconds': round(time.monotonic() - started, 4),
                   'stdout': result.stdout, 'stderr': result.stderr, 'passed': ok})
    if not ok:
        raise AssertionError((label, result.returncode, result.stdout[-1000:], result.stderr[-1000:]))
    return result


try:
    for rel in ['lean/lean-toolchain', 'tools/verify.py']:
        copy(ROOT / rel, rel)
    needed = [(old, new) for old, new in pathmap.items()
              if old.startswith('lean/P196/Sprint/Agent04/')
              or old.startswith('lean/P196/Agent117RemainingCycles/Cycle')
              or old in ['lean/P196/Agent124FourDigit/A124F4Entries.lean',
                         'lean/P196/Agent124FourDigit/A124F5Entries.lean',
                         'lean/P196/Agent124PrefixFiveSix/Agent124PrefixSummary.lean']]
    assert len(needed) == 20
    for old, new in needed:
        original = (ROOT / old).read_text()
        transformed = ''.join(('import ' + ' '.join(modulemap.get(token, token) for token in line[7:].strip().split()) + '\n')
                              if line.startswith('import ') else line
                              for line in original.splitlines(keepends=True))
        assert transformed == (PEER / new).read_text(), ('unexpected source transformation', old, new)
        copy(PEER / new, new)
    for rel in ['absref.py', 'check_ref.py', 'witness_anatomy.py', 'gen_lean_prefixes.py',
                'gen_lean_realized.py', 'check_generated_sources.py', 'Realized.lean.in',
                'results/entry_k7.tsv']:
        package_rel = 'research/prefixes/cycle-anatomy/' + rel
        copy(ROOT / package_rel, package_rel)
    for rel in ['research/prefixes/statement-fidelity/check_lists.py',
                'research/prefixes/statement-fidelity/compare_bounds.py',
                'research/prefixes/delay-witnesses/tools/extract_entries.py']:
        copy(ROOT / rel, rel)
    cycle = FIXTURE / 'research/prefixes/cycle-anatomy'
    run('all fourteen mapped cycle witnesses', [sys.executable, cycle / 'check_ref.py', '3'],
        contains=('ALL OK', 'prefix 112', 'prefix 952'))
    run('all fourteen anatomy records', [sys.executable, cycle / 'witness_anatomy.py'],
        contains=('112\t8\t', '952\t7\t'))
    run('generator source correspondence', [sys.executable, cycle / 'check_generated_sources.py',
        '--output-dir', OUT / 'generator-output'], contains=('"realized": true', '"prefixes_k7": true'))
    reader = FIXTURE / 'research/prefixes/statement-fidelity/check_lists.py'
    run('1730 exact mapped prefix entries', [sys.executable, reader],
        contains=('1730 entries, 1730 distinct prefixes', 'invalid=0 duplicates=0'))
    run('mapped ancestry summary reader', [sys.executable, '-c',
        "import sys;sys.path.insert(0,sys.argv[1]);import compare_bounds;rows=compare_bounds.claims();assert len(rows)==1769,len(rows);print('1769 retained claims loaded')",
        reader.parent], contains=('1769 retained claims loaded',))
    extractdir = OUT / 'entry-output'; extractdir.mkdir(exist_ok=True)
    run('mapped delay input extraction', [sys.executable,
        FIXTURE / 'research/prefixes/delay-witnesses/tools/extract_entries.py', FIXTURE / 'lean/P196'],
        cwd=extractdir, contains=('1730 distinct prefixes',))
    data = json.loads((extractdir / 'repo_bounds.json').read_text())
    assert len(data) == 1730
    witnesses = FIXTURE / 'lean/P196/Obstructions/PrefixAbstraction/ReachableCycles'
    target = witnesses / 'Prefix112Columns8.lean'
    saved = target.read_bytes()
    hidden = target.with_suffix('.missing')
    target.rename(hidden)
    try:
        for script in ['check_ref.py', 'witness_anatomy.py']:
            run('reject missing witness: ' + script, [sys.executable, cycle / script, '1']
                if script == 'check_ref.py' else [sys.executable, cycle / script], expected=1,
                contains=('Expected the 14 registered cycle witnesses',))
    finally:
        hidden.rename(target)
    wrong = witnesses / 'Prefix999Columns8.lean'; target.rename(wrong)
    try:
        for script in ['check_ref.py', 'witness_anatomy.py']:
            run('reject substituted filename: ' + script, [sys.executable, cycle / script, '1']
                if script == 'check_ref.py' else [sys.executable, cycle / script], expected=1,
                contains=('Prefix112Columns8.lean', 'Prefix999Columns8.lean'))
    finally:
        wrong.rename(target)
    changed, count = re.subn(rb'(def cycleData : List Nat := \[)\d+', rb'\g<1>0', saved, count=1)
    assert count == 1 and changed != saved
    target.write_bytes(changed)
    try:
        run('reject invalid retained edge: check_ref.py', [sys.executable, cycle / 'check_ref.py', '1'],
            expected=1, contains=('FAILED',))
        run('reject invalid retained edge: witness_anatomy.py', [sys.executable, cycle / 'witness_anatomy.py'],
            expected=1, contains=('AssertionError',))
    finally:
        target.write_bytes(saved)
    frozen = []
    for row in json.loads((ROOT / 'docs/audit/migrations/prefix-research.json').read_text())['moves']:
        if row.get('reference_policy') == 'historical':
            data = (ROOT / row['new_path']).read_bytes()
            blob = hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()
            assert blob == row['old_blob'], row['new_path']
            frozen.append(row['new_path'])
    success = True
except Exception as exc:
    success = False
    error = repr(exc)
finally:
    report = {'schema_version': 1, 'scope': 'Path and input-validation regression; no Lean compilation or replay.',
              'source_map': ident(Path('/workspace/scratch/0e60c83795ff/lean-path-map.json')),
              'source_fixture_origin': str(PEER), 'fixture': str(FIXTURE), 'inputs': inputs,
              'tests': checks, 'all_passed': success, 'error': None if success else error,
              'frozen_files_verified': len(frozen) if success else None, 'lean_commands_run': 0}
    (OUT / 'verification.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'all_passed': success, 'checks': len(checks), 'frozen_files_verified': report['frozen_files_verified'],
                      'error': report['error'], 'receipt': str(OUT / 'verification.json')}, indent=2))
if not success:
    raise SystemExit(1)
