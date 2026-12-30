#!/usr/bin/env python3
"""Reproduce the standalone nongrowing-nine depth checkpoint."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import time

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('providers', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--verify-inputs-only', action='store_true')
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / 'depth-verification.json').read_text())
    lean, checker = shutil.which('lean'), shutil.which('lean4checker')
    if not lean or not checker:
        raise SystemExit('Put Lean 4.19.0 and lean4checker on PATH.')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if not re.search(r'\bversion 4\.19\.0(?:,|\))', version):
        raise SystemExit('The required compiler is Lean 4.19.0: ' + version)
    providers = args.providers.resolve(strict=True)
    for record in manifest['providers']:
        path = providers / (record['module'].replace('.', '/') + '.olean')
        if not path.is_file() or digest(path) != record['object_sha256']:
            raise SystemExit('Missing or different provider object: ' + str(path))
    for record in manifest['modules']:
        name = record['module'].split('.')[-1]
        path = here / (name + '.lean.in')
        if not path.is_file() or digest(path) != record['source_sha256']:
            raise SystemExit('Missing or different checked source: ' + str(path))
    print('Input identities verified: ' + version, flush=True)
    if args.verify_inputs_only:
        return
    if args.output:
        work = args.output.resolve()
        work.mkdir(parents=True, exist_ok=False)
    else:
        work = Path(tempfile.mkdtemp(prefix='p196-depth-replay-'))
    target = work / 'P196/Direct196Inverse'
    target.mkdir(parents=True)
    for record in manifest['modules']:
        name = record['module'].split('.')[-1]
        shutil.copyfile(here / (name + '.lean.in'), target / (name + '.lean'))
    shutil.copyfile(here / 'DepthAudit.lean.in', work / 'Audit.lean')
    env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + str(providers))
    logdir = work / 'logs'
    logdir.mkdir()
    def execute(name, command):
        started = time.monotonic()
        result = subprocess.run(command, cwd=work, env=env, capture_output=True,
                                text=True, timeout=1200)
        log = '$ ' + ' '.join(command) + '\n' + result.stdout + result.stderr
        log += '\nEXIT ' + str(result.returncode)
        log += '\nSECONDS ' + str(time.monotonic() - started) + '\n'
        (logdir / (name + '.log')).write_text(log)
        print(name, result.returncode, flush=True)
        if result.returncode:
            raise SystemExit('Failed; exact log: ' + str(logdir / (name + '.log')))
        return result.stdout
    for record in manifest['modules']:
        module = record['module']
        stem = module.replace('.', '/')
        execute(module + '.compile', [lean, '-j1', '-s131072', '-D', 'Elab.async=false',
                '-D', 'warningAsError=true', '-o', stem + '.olean', stem + '.lean'])
        before = digest(work / (stem + '.olean'))
        execute(module + '.replay', [checker, module])
        if digest(work / (stem + '.olean')) != before:
            raise SystemExit('Replay changed object: ' + module)
    audit = execute('audit', [lean, '-j1', '-D', 'Elab.async=false', '-D',
                             'warningAsError=true', 'Audit.lean'])
    expected = set(re.findall(r'^#print axioms (\S+)',
                             (work / 'Audit.lean').read_text(), re.M))
    found = {m.group(1): {a.strip() for a in m.group(2).split(',') if a.strip()}
             for m in re.finditer(r"'([^']+)' depends on axioms: \[(.*?)\]", audit, re.S)}
    for match in re.finditer(r"'([^']+)' does not depend on any axioms", audit):
        found[match.group(1)] = set()
    if set(found) != expected or any(not axioms <= {'propext', 'Classical.choice', 'Quot.sound'}
                                     for axioms in found.values()):
        raise SystemExit('Axiom audit incomplete or outside the permitted set.')
    print('All ' + str(len(expected)) + ' endpoint audits passed. Evidence: ' + str(work))

if __name__ == '__main__':
    main()
