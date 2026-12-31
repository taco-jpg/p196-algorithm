#!/usr/bin/env python3
"""Verify the exact temporary-branch relay lease and every raw file identity."""
from pathlib import Path
import ast,hashlib,json,os,subprocess,sys
from io_exact import exact,pin,relative
D=Path(__file__).resolve().parent;P=D.parent;repo=Path(os.environ['GITHUB_WORKSPACE']).resolve()
raw=(D/'activation_policy.json').read_bytes()
assert len(sys.argv)==2 and hashlib.sha256(raw).hexdigest()==sys.argv[1]
p=json.loads(raw);event=json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_bytes())
assert os.environ['GITHUB_REPOSITORY']==p['repository']=='taco-jpg/p196-algorithm'
assert os.environ['GITHUB_EVENT_NAME']=='push' and os.environ['GITHUB_REF']=='refs/heads/'+p['branch']
assert os.environ['GITHUB_RUN_ATTEMPT']=='1' and os.environ['GITHUB_JOB']=='relay'
assert event['before']==p['expected_branch_head'] and event['after']==os.environ['GITHUB_SHA']
assert event.get('forced') is False and event.get('deleted') is False
def git(*args):return subprocess.check_output(['git','-C',str(repo),*args])
assert git('rev-parse','HEAD').decode().strip()==os.environ['GITHUB_SHA']
assert git('show','-s','--format=%P','HEAD').decode().split()==[p['expected_branch_head']]
changed=set(filter(None,git('diff','--name-only','--no-renames',p['expected_branch_head'],'HEAD').decode().splitlines()))
expected={}
for name,row in p['repository_files'].items():
 relative(name);q=P/name
 assert q.is_file() and not q.is_symlink()
 b=q.read_bytes()
 if name=='hosted/activation_policy.json':
  assert b==raw;wanted=pin(raw)
 else:
  exact(b,row);wanted=row
 if name.endswith('.py'):ast.parse(b.decode('utf-8'),filename=name)
 assert not name.endswith('.lean')
 expected[p['packet_path']+'/'+name]=dict(mode='100644',type='blob',sha=wanted['git_blob'])
template=(D/'workflow.template.yml').read_bytes()
assert template.count(b'__POLICY_SHA256__')==1
workflow=template.replace(b'__POLICY_SHA256__',sys.argv[1].encode('ascii'))
assert (repo/p['workflow_path']).read_bytes()==workflow
expected[p['workflow_path']]=dict(mode='100644',type='blob',sha=pin(workflow)['git_blob'])
assert changed==set(expected) and git('status','--porcelain')==b''
observed={}
for entry in git('ls-tree','-rz','--full-tree','HEAD','--',*sorted(expected)).split(b'\0'):
 if not entry:continue
 head,name=entry.split(b'\t',1);mode,kind,sha=head.decode('ascii').split()
 name=name.decode('utf-8');assert name not in observed
 observed[name]=dict(mode=mode,type=kind,sha=sha)
assert observed==expected
assert p['proof_actions']==0 and p['provider_replays']==0 and p['ref_mutations_by_workflow']==0
assert p['generated_catalog_files']=={}
assert p['artifact']['id']==18187644053 and p['artifact']['run_id']==52624858656
assert p['artifact']['commit']==p['expected_branch_head']
assert p['unchanged_native_workflow']=='.github/workflows/research-direct196-root116-normalization-v1.yml'
assert git('diff','--name-only',p['expected_branch_head'],'HEAD','--',p['unchanged_native_workflow']).strip()==b''
e=Path(os.environ['RUNNER_TEMP'])/'p196-two-independent-activation';e.mkdir()
record=dict(schema='p196.maintenance.relay.activation.v1',status='PASS_EXACT_READ_ONLY_RELAY_SCOPE',job=os.environ['GITHUB_JOB'],repository=p['repository'],branch=p['branch'],expected_parent=p['expected_branch_head'],actual_commit=os.environ['GITHUB_SHA'],run_id=int(os.environ['GITHUB_RUN_ID']),run_attempt=1,changed_paths=sorted(changed),git_entries=observed,raw_workflow=pin(workflow),policy_sha256=hashlib.sha256(raw).hexdigest(),proof_actions=0,provider_replays=0,ref_mutations=0)
(e/'guard.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'status':record['status'],'changed_paths':len(changed),'proof_actions':0}))
