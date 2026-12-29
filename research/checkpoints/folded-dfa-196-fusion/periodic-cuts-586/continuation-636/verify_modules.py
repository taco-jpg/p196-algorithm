#!/usr/bin/env python3
"""Strict compile, pinned kernel replay, and fresh imported axiom audit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import time

ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
CHECKER_SHA256 = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8*1024**3, 8*1024**3))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean', required=True)
    parser.add_argument('--checker', required=True)
    parser.add_argument('--stages', default='compile,kernel,audit')
    parser.add_argument('modules', nargs='+')
    args = parser.parse_args()
    lean, checker = Path(args.lean).resolve(), Path(args.checker).resolve()
    assert digest(checker) == CHECKER_SHA256, 'Unexpected checker binary'
    env = os.environ.copy()
    env['PATH'] = str(lean.parent) + os.pathsep + env['PATH']
    env['LEAN_PATH'] = os.pathsep.join([str(ROOT), str(ROOT/'imports')])
    version = subprocess.check_output([str(lean), '--version'], text=True).strip()
    assert '4.19.0' in version, version
    (ROOT/'logs').mkdir(exist_ok=True)
    (ROOT/'receipts').mkdir(exist_ok=True)
    for module in args.modules:
        source = ROOT/(module+'.lean')
        name, cwd = source.stem, source.parent
        text = source.read_text()
        namespace = re.search(r'^namespace (\S+)', text, re.M).group(1)
        names = re.findall(r'^#print axioms (\S+)', text, re.M)
        full_names = [n if n.startswith(namespace+'.') else namespace+'.'+n for n in names]
        audit = cwd/('Audit'+name+'.lean')
        audit.write_text('import '+name+'\n'+''.join('#print axioms '+n+'\n' for n in full_names))
        commands = {
            'compile': [str(lean), '-j1', '-DElab.async=false', '-DwarningAsError=true',
                        '-o', name+'.olean', name+'.lean'],
            'kernel': [str(checker), name],
            'audit': [str(lean), '-j1', '-DElab.async=false', '-DwarningAsError=true', audit.name],
        }
        for phase in args.stages.split(','):
            start = time.monotonic()
            result = subprocess.run(commands[phase], cwd=cwd, env=env, text=True,
                                    capture_output=True, timeout=1200, preexec_fn=limits)
            output = result.stdout + result.stderr
            log = ROOT/'logs'/(name+'.'+phase+'.log')
            attempt = 1
            while (ROOT/'logs'/(name+'.'+phase+f'.attempt{attempt}.log')).exists():
                attempt += 1
            if log.exists():
                log.rename(ROOT/'logs'/(name+'.'+phase+f'.attempt{attempt}.log'))
            log.write_text('$ '+' '.join(commands[phase])+'\n'+output+'\nEXIT '+str(result.returncode)+'\n')
            receipt = {
                'module': module, 'phase': phase, 'command': commands[phase],
                'cwd': str(cwd), 'LEAN_PATH': env['LEAN_PATH'], 'toolchain': version,
                'checker_commit': 'e11f65c651edd58d68ba260015d2bfde5102cd7f',
                'checker_sha256': CHECKER_SHA256,
                'source_sha256': digest(source), 'object_sha256': digest(source.with_suffix('.olean')),
                'log_sha256': digest(log), 'returncode': result.returncode,
                'elapsed_seconds': time.monotonic()-start, 'audited_endpoints': full_names,
            }
            (ROOT/'receipts'/(name+'.'+phase+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
            print(name, phase, 'EXIT', result.returncode, flush=True)
            if result.returncode:
                (ROOT/'failed_sources').mkdir(exist_ok=True)
                (ROOT/'failed_sources'/(name+f'.{phase}.{attempt}.lean.txt')).write_bytes(source.read_bytes())
                print(output[-10000:],flush=True)
                raise SystemExit(result.returncode)
            if phase in {'compile','audit'}:
                assert 'sorryAx' not in output
                for group in re.findall(r'depends on axioms: \[([^]]*)\]', output):
                    assert {x.strip() for x in group.split(',')} <= ALLOWED
                if phase=='audit':
                    assert len(re.findall(r"^'", output, re.M)) == len(full_names)

if __name__ == '__main__':
    main()
