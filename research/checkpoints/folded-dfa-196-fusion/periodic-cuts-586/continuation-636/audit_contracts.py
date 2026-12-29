#!/usr/bin/env python3
"""Record the literal imported types and axioms of this checkpoint's claims."""
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
lean = Path(sys.argv[1]).resolve()
modules = ['DoubleStrip', 'BalancedTime12', 'DoubleArithmetic', 'BalancedNumeric',
           'imports/FixedTrigger']
records = []
lines = ['import BalancedNumeric', 'import FixedTrigger',
         'set_option format.width 160', 'set_option pp.universes true']
for module in modules:
    p = ROOT/(module+'.lean')
    text = p.read_text()
    namespace = re.search(r'^namespace (\S+)', text, re.M).group(1)
    names = [namespace+'.'+n for n in re.findall(r'^#print axioms (\S+)', text, re.M)]
    lines += [line for n in names for line in ['#check '+n, '#print axioms '+n]]
    records.append({'module':module, 'endpoints':names,
                    'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
                    'object_sha256':hashlib.sha256(p.with_suffix('.olean').read_bytes()).hexdigest()})
source = ROOT/'Contracts.lean'
source.write_text('\n'.join(lines)+'\n')
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join([str(ROOT),str(ROOT/'imports')])
command = [str(lean),'-j1','-DElab.async=false','-DwarningAsError=true',source.name]
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
start = time.monotonic()
run = subprocess.run(command,cwd=ROOT,env=env,capture_output=True,text=True,
                     timeout=1200,preexec_fn=limits)
output = run.stdout+run.stderr
log = ROOT/'logs/Contracts.audit.log'
log.write_text('$ '+' '.join(command)+'\n'+output+'\nEXIT '+str(run.returncode)+'\n')
receipt = {'command':command,'returncode':run.returncode,
           'elapsed_seconds':time.monotonic()-start,'modules':records,
           'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
           'log_sha256':hashlib.sha256(log.read_bytes()).hexdigest()}
(ROOT/'receipts/Contracts.audit.json').write_text(json.dumps(receipt,indent=2)+'\n')
assert run.returncode == 0, output
assert 'sorryAx' not in output
for group in re.findall(r'depends on axioms: \[([^]]*)\]',output):
    assert set(x.strip() for x in group.split(',')) <= {'propext','Classical.choice','Quot.sound'}
assert len(re.findall(r"^'",output,re.M)) == sum(len(r['endpoints']) for r in records)
print(json.dumps({'returncode':run.returncode,'audited_endpoints':sum(len(r['endpoints']) for r in records),
                  'log_sha256':receipt['log_sha256']},indent=2))
