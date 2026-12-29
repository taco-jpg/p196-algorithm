#!/usr/bin/env python3
"""Verify an acyclic reviewed commit-message manifest before maintenance or native work."""
from pathlib import Path
import ast,hashlib,json,os,re,subprocess,sys
from io_exact import blob,exact,pin,relative,write_new
D=Path(__file__).resolve().parent;repo=Path(os.environ['GITHUB_WORKSPACE']).resolve()
raw=(D/'activation_policy.json').read_bytes()
assert len(sys.argv)==2 and hashlib.sha256(raw).hexdigest()==sys.argv[1]
p=json.loads(raw);event=json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_bytes())
assert os.environ['GITHUB_REPOSITORY']==p['repository']=='taco-jpg/p196-algorithm'
assert os.environ['GITHUB_EVENT_NAME']=='push' and os.environ['GITHUB_REF']=='refs/heads/'+p['branch']
assert os.environ['GITHUB_RUN_ATTEMPT']=='1' and os.environ['GITHUB_JOB'] in ('maintenance','exact-two')
assert event.get('forced') is False and event.get('deleted') is False
def git(*args):return subprocess.check_output(['git','-C',str(repo),*args])
def sha(s):return isinstance(s,str) and re.fullmatch('[0-9a-f]{40}',s)
def entries(rev,names):
 out={}
 for line in git('ls-tree','-rz','--full-tree',rev,'--',*sorted(names)).split(b'\0'):
  if not line:continue
  head,name=line.split(b'\t',1);mode,kind,value=head.decode('ascii').split()
  name=name.decode('utf-8');assert name not in out
  out[name]=dict(mode=mode,type=kind,sha=value)
 return out
head=os.environ['GITHUB_SHA'];assert sha(head) and git('rev-parse','HEAD').decode().strip()==head
message=git('show','-s','--format=%B','HEAD').decode('utf-8')
matches=re.findall(r'^P196-Reviewed-Manifest: ([1-9][0-9]*) ([0-9a-f]{64}) ([0-9a-f]{40})$',message,re.M)
assert len(matches)==1 and message.count('P196-Reviewed-Manifest:')==1
size,digest,oid=matches[0];size=int(size);assert size<=p['review_manifest_max_bytes']
wanted=dict(bytes=size,sha256=digest,git_blob=oid)
cache=Path(os.environ['RUNNER_TEMP'])/'p196-review-manifest-cache'
review_raw=blob(wanted,cache);m=json.loads(review_raw)
assert m['schema']=='p196.acyclic-reviewed-activation.v1'
assert m['repository']==p['repository'] and m['branch']==p['branch'] and m['scope_id']==p['scope_id']
assert m['base_anchor']==p['base_anchor'] and sha(m['expected_parent']) and sha(m['reviewed_tree'])
assert 'future_commit' not in m and 'head_commit' not in m
assert event['before']==m['expected_parent'] and event['after']==head
assert git('show','-s','--format=%P','HEAD').decode().split()==[m['expected_parent']]
assert git('rev-parse','HEAD^{tree}').decode().strip()==m['reviewed_tree']
assert m['policy']==pin(raw)
template=(D/'workflow.template.yml').read_bytes()
assert template.count(b'__POLICY_SHA256__')==1
workflow=template.replace(b'__POLICY_SHA256__',sys.argv[1].encode('ascii'))
assert (repo/p['workflow_path']).read_bytes()==workflow
assert m['raw_workflow']==pin(workflow)
required={}
for name,row in p['required_files'].items():
 relative(name);q=repo/name
 assert q.is_file() and not q.is_symlink()
 b=q.read_bytes()
 if row.get('self_policy') is True:
  assert name==p['packet_path']+'/hosted/activation_policy.json' and b==raw;v=pin(raw)
 else:exact(b,row);v=row
 if name.startswith(p['packet_path']+'/hosted/') and name.endswith('.py'):ast.parse(b.decode('utf-8'),filename=name)
 assert not name.endswith('.lean')
 required[name]=dict(mode='100644',type='blob',sha=v['git_blob'])
required[p['workflow_path']]=dict(mode='100644',type='blob',sha=pin(workflow)['git_blob'])
assert entries('HEAD',required)==required
catalog_raw=git('show','HEAD:tools/research_catalog.py');exact(catalog_raw,p['catalog_tool'])
tree=ast.parse(catalog_raw.decode('utf-8'));declared=[]
for node in tree.body:
 if isinstance(node,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='OUTPUTS' for t in node.targets):
  declared=list(ast.literal_eval(node.value))
assert declared and len(declared)==len(set(declared))
for name in declared:relative(name)
generated=m['generated_catalog_files'];assert isinstance(generated,dict) and set(generated)<=set(declared)
for name,row in generated.items():
 b=git('show','HEAD:'+name);exact(b,row)
 q=repo/name
 if q.exists():assert q.is_file() and not q.is_symlink();exact(q.read_bytes(),row)
 required[name]=dict(mode='100644',type='blob',sha=row['git_blob'])
assert m['reviewed_git_entries']==required and entries('HEAD',required)==required
actual_changed=set(filter(None,git('diff','--name-only','--no-renames',m['expected_parent'],'HEAD').decode().splitlines()))
changes=m['changes'];assert isinstance(changes,dict) and actual_changed==set(changes)
before=entries(m['expected_parent'],changes);after=entries('HEAD',changes)
for name,row in changes.items():
 relative(name);assert row==dict(before=before.get(name),after=after.get(name))
 assert row['before']!=row['after']
phase=m['phase']
if phase=='INITIAL_SOURCE_FIX':
 assert m['expected_parent']==p['base_anchor'] and m['source_ready_commit'] is None
 assert set(changes)==set(p['source_changes']) and generated=={} and m['native_allowed'] is False
 for name,expected_before in p['source_changes'].items():
  assert changes[name]['before']==expected_before
  assert changes[name]['after']==required.get(name)
elif phase=='GENERATED_OUTPUT_STAGING':
 source=m['source_ready_commit'];assert sha(source) and source==m['expected_parent']
 assert git('show','-s','--format=%P',source).decode().split()==[p['base_anchor']]
 source_changed=set(filter(None,git('diff','--name-only','--no-renames',p['base_anchor'],source).decode().splitlines()))
 assert source_changed==set(p['source_changes'])
 source_before=entries(p['base_anchor'],source_changed);source_after=entries(source,source_changed)
 for name,expected_before in p['source_changes'].items():
  assert source_before.get(name)==expected_before and source_after.get(name)==required.get(name)
 assert set(changes)==set(generated) and set(changes)<=set(declared)
 assert all(row['after'] is not None and row['after']['mode']=='100644' and row['after']['type']=='blob' for row in changes.values())
 assert m['native_allowed'] is True
else:raise AssertionError('Unreviewed activation phase')
assert git('status','--porcelain')==b''
assert p['new_targets']==['P196.Direct196Overflow.BTwoEightNineFourthBound','P196.Direct196Overflow.BOneFiveTenFourthLowerBound']
assert p['accepted_providers']==124 and p['new_native_actions']==8
assert p['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1,cpu_count=1)
assert p['unknown_execution']==dict(session=8810,status='HOST_LOSS_UNKNOWN',read_or_resume=False)
if os.environ['GITHUB_JOB']=='exact-two':assert phase=='GENERATED_OUTPUT_STAGING' and m['native_allowed'] is True
E=Path(os.environ['RUNNER_TEMP'])/'p196-two-independent-activation';E.mkdir(exist_ok=True)
write_new(E/'detached_review_manifest.json',review_raw)
record=dict(schema='p196.acyclic-activation.actual-guard.v1',status='PASS_EXACT_REVIEWED_TREE_AND_RAW_GIT_IDENTITIES',job=os.environ['GITHUB_JOB'],phase=phase,repository=p['repository'],branch=p['branch'],actual_commit=head,actual_tree=m['reviewed_tree'],parent=m['expected_parent'],run_id=int(os.environ['GITHUB_RUN_ID']),run_attempt=1,detached_manifest=wanted,policy=pin(raw),raw_workflow=pin(workflow),changes=changes,reviewed_git_entries=required,native_allowed=m['native_allowed'],native_actions=0,provider_replays=0,ref_mutations=0)
write_new(E/'guard.json',(json.dumps(record,indent=2)+'\n').encode())
with open(os.environ['GITHUB_OUTPUT'],'a') as out:out.write('native_allowed='+str(m['native_allowed']).lower()+'\n')
print(json.dumps(dict(status=record['status'],phase=phase,changed_paths=len(changes),reviewed_files=len(required),native_allowed=m['native_allowed'],native_actions=0)),flush=True)
