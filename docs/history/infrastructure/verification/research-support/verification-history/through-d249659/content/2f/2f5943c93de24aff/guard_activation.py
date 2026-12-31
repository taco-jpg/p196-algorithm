#!/usr/bin/env python3
"""Authenticate one reviewed push on the existing owned research branch."""
from pathlib import Path
import ast,hashlib,json,os,subprocess,sys
from io_exact import exact,relative
D=Path(__file__).resolve().parent;P=D.parent;repo=Path(os.environ['GITHUB_WORKSPACE']).resolve()
raw=(D/'activation_policy.json').read_bytes()
assert len(sys.argv)==2 and hashlib.sha256(raw).hexdigest()==sys.argv[1]
p=json.loads(raw);event=json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_bytes())
assert os.environ['GITHUB_REPOSITORY']==p['repository']=='taco-jpg/p196-algorithm'
assert os.environ['GITHUB_EVENT_NAME']=='push'
assert os.environ['GITHUB_REF']=='refs/heads/'+p['branch']
assert os.environ['GITHUB_RUN_ATTEMPT']=='1','A rerun is not a new authorized attempt'
assert event['before']==p['expected_branch_head']
assert event['after']==os.environ['GITHUB_SHA'] and event.get('forced') is False and event.get('deleted') is False
def git(*args):return subprocess.check_output(['git','-C',str(repo),*args],text=True).strip()
assert git('rev-parse','HEAD')==os.environ['GITHUB_SHA']
assert git('show','-s','--format=%P','HEAD').split()==[p['expected_branch_head']]
changed=set(filter(None,git('diff','--name-only','--no-renames',p['expected_branch_head'],'HEAD').splitlines()))
allowed={p['packet_path']+'/'+x for x in p['repository_files']}|{p['workflow_path']}
assert changed==allowed,('Activation diff differs from the reviewed file set',sorted(changed^allowed))
assert git('status','--porcelain')==''
assert (repo/p['workflow_path']).read_text()==(D/'workflow.template.yml').read_text().replace('__POLICY_SHA256__',sys.argv[1]),'Workflow differs from the exact reviewed template'
for name,row in p['repository_files'].items():
 if name=='hosted/activation_policy.json':continue
 relative(name);q=P/name;assert q.is_file() and not q.is_symlink();exact(q.read_bytes(),row)
 if name.endswith('.py') and not name.startswith('reference/'):ast.parse(q.read_text(),filename=name)
assert p['new_targets']==['P196.Direct196Overflow.BTwoFourteenTwelveSixReturn','P196.Direct196Overflow.BTenFifteenZeroFourth']
assert p['old124']['accepted_provider_count']==124 and p['new_actions']==8
assert p['unknown_execution']=={'session':8810,'status':'HOST_LOSS_UNKNOWN','read_or_resume':False}
assert p['limits']=={'seconds_per_action':1200,'address_space_bytes':8589934592,'threads':1,'cpu_count':1}
e=Path(os.environ['RUNNER_TEMP'])/'p196-two-independent-activation';e.mkdir()
record=dict(schema='p196.two-independent.activation-guard.v1',status='PASS_BEFORE_RESTORATION',repository=p['repository'],branch=p['branch'],expected_parent=p['expected_branch_head'],actual_commit=os.environ['GITHUB_SHA'],run_id=int(os.environ['GITHUB_RUN_ID']),run_attempt=1,changed_paths=sorted(changed),policy_sha256=hashlib.sha256(raw).hexdigest(),ref_mutations=0,provider_rebuilds=0,provider_replays=0,native_actions=0)
(e/'guard.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'status':record['status'],'changed_paths':len(changed),'native_actions':0}))
