#!/usr/bin/env python3
"""Run the unchanged current-main publication metadata gates once."""
import ast
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = Path('/workspace/library-files/.scratch-e8-main-integration-v1')
BASE = '8a17c5b481aa8e5d06f07f19143caad9594c6506'
OUT = HERE/'validation_03'
assert not OUT.exists()
ready = json.loads((HERE/'CANDIDATE_READY_8A17.json').read_text())
assert ready['base_commit'] == BASE and ready['payload_complete'] is True
policy = json.loads((HERE/'BASELINE_POLICY_PREFLIGHT_8A17_COMPLETE.json').read_text())
assert policy['base'] == BASE and policy['status'] == 'PASS'
assert all(x['same'] for x in policy['registry'])
for row in policy['verification_control_bytes']:
    assert hashlib.sha256((ROOT/row['path']).read_bytes()).hexdigest() == row['sha256']
env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', MALLOC_ARENA_MAX='1',
           GIT_TERMINAL_PROMPT='0', GIT_NO_LAZY_FETCH='1')
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,env=env,text=True).strip()==BASE
changes = subprocess.check_output(['git','diff','--name-only','--no-renames','-z',BASE,'--'],cwd=ROOT,env=env).split(b'\0')
untracked = subprocess.check_output(['git','ls-files','--others','--exclude-standard','-z'],cwd=ROOT,env=env).split(b'\0')
paths = sorted(set(x.decode() for x in changes+untracked if x))
allowed_tool_changes = {'tools/research_catalog.py','tools/test_research_catalog.py',
    'tools/reference_audit_support.py','tools/reference_snapshot_context.py',
    'tools/test_reference_snapshot_context.py','tools/test_native_source_delta_context.py'}
assert not any(x.startswith('lean/') or (x.startswith('tools/') and x not in allowed_tool_changes) for x in paths)
repair = ready['reviewed_catalog_forward_port']
for rel, expected in repair['installed_hashes'].items():
    assert hashlib.sha256((ROOT/rel).read_bytes()).hexdigest() == expected
for rel, expected in ready['reviewed_reference_context_adapter']['installed_hashes'].items():
    assert hashlib.sha256((ROOT/rel).read_bytes()).hexdigest() == expected
OUT.mkdir()
steps=[
    ('maintenance_tests',['python3','-B','-m','unittest','discover','-s','tools','-p','test_*.py'],2*1024**3,600,650),
    ('catalog_write',['python3','tools/research_catalog.py','--write'],512*1024**2,600,650),
    ('catalog_check',['python3','tools/research_catalog.py','--check'],512*1024**2,600,650),
    ('references',['python3','tools/check_references.py','--check'],1024**3,600,650),
    ('checkpoints',['python3','tools/audit_checkpoints.py','--check'],1024**3,600,650),
    ('preservation',['python3','tools/audit_preservation.py','--check'],512*1024**2,600,650),
    ('canonical_changed',['python3','tools/verify.py','--changed',BASE],1024**3,600,650),
]
cpu = 8 if 8 in os.sched_getaffinity(0) else min(os.sched_getaffinity(0))
master={'schema':'e8-main-metadata-validation-v1','base_commit':BASE,
        'status':'RUNNING','candidate_ready':ready,'steps':[],
        'previous_attempt':'validation_02/execution.json',
        'previous_failure':'Historical source-delta ZIP catalogs lacked their exact source context; 10593 archive and 17 literal failures are preserved.',
        'compiler_checker_intake_query_invocations_requested':0,
        'metadata_only':True,'ref_mutations':0}
def write():
    (OUT/'execution.json').write_text(json.dumps(master,indent=2,sort_keys=True)+'\n')
write()
for name,argv,memory,cpusec,wall in steps:
    row={'name':name,'argv':argv,'cwd':str(ROOT),'status':'INVOCATION_STARTED',
         'limits':{'cpu':cpu,'address_space_bytes':memory,'cpu_seconds':cpusec,'wall_seconds':wall},
         'stdout':name+'.stdout.log','stderr':name+'.stderr.log'}
    master['steps'].append(row);write()
    def limits():
        os.sched_setaffinity(0,{cpu})
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        resource.setrlimit(resource.RLIMIT_CPU,(cpusec,cpusec+1))
        resource.setrlimit(resource.RLIMIT_AS,(memory,memory))
    start=time.monotonic()
    with (OUT/row['stdout']).open('wb') as so,(OUT/row['stderr']).open('wb') as se:
        child=subprocess.Popen(argv,cwd=ROOT,env=env,stdout=so,stderr=se,
                               preexec_fn=limits,start_new_session=True)
        try: code=child.wait(timeout=wall)
        except subprocess.TimeoutExpired:
            os.killpg(child.pid,signal.SIGKILL);code=child.wait();row['wall_timeout']=True
    row.update(status='PASS' if code==0 else 'FAILED',exit_code=code,seconds=time.monotonic()-start)
    for label in ['stdout','stderr']:
        b=(OUT/row[label]).read_bytes();row[label+'_sha256']=hashlib.sha256(b).hexdigest();row[label+'_bytes']=len(b)
    write();print(json.dumps({k:row[k] for k in ['name','status','exit_code','seconds']},sort_keys=True),flush=True)
    if code!=0:
        master['status']='FAILED_PRESERVED';write();raise SystemExit(code if code>0 else 1)
master['status']='ALL_REQUIRED_METADATA_GATES_PASS'
write()
