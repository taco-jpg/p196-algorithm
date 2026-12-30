from pathlib import Path
import argparse
import hashlib
import json
import os
import resource
import subprocess
import time

ROOT = Path(__file__).resolve().parent.parent
EVIDENCE = Path(__file__).resolve().parent
PROJECT = ROOT / 'lean'
CHECKER = '/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (8*1024**3, 8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))


p = argparse.ArgumentParser()
p.add_argument('label')
p.add_argument('phase', choices=['compile','replay','audit'])
p.add_argument('module')
args = p.parse_args()
source = PROJECT / (args.module.replace('.','/') + '.lean')
object_path = PROJECT / '.lake/build/lib/lean' / (args.module.replace('.','/') + '.olean')
env = os.environ.copy()
env['PATH'] = '/tmp/lean-4.19.0-linux/bin:/usr/local/bin:/usr/bin:/bin'
if args.phase == 'compile':
    command = ['lake','env','lean','-j1','-o',str(object_path),str(source)]
    (EVIDENCE/(args.label+'-source.lean')).write_bytes(source.read_bytes())
elif args.phase == 'replay':
    command = ['lake','env',CHECKER,args.module]
else:
    source = EVIDENCE / args.module
    command = ['lake','env','lean','-j1',str(source)]
log_path = EVIDENCE / (args.label+'-'+args.phase+'.log')
object_before = digest(object_path)
start = time.monotonic()
with log_path.open('wb') as log:
    run = subprocess.run(command,cwd=PROJECT,env=env,stdout=log,
                         stderr=subprocess.STDOUT,timeout=1200,preexec_fn=limits)
record = dict(command=command,cwd=str(PROJECT),phase=args.phase,
              source_sha256=digest(source),object_sha256_before=object_before,
              object_sha256_after=digest(object_path),
              elapsed_seconds=time.monotonic()-start,exit_code=run.returncode,
              log_path=log_path.name)
(EVIDENCE/(args.label+'-'+args.phase+'-command.json')).write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record),flush=True)
print(log_path.read_text(),flush=True)
raise SystemExit(run.returncode)
