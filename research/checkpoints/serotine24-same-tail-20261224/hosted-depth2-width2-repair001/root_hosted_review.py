#!/usr/bin/env python3
"""Independent final width2 repair route review; native execution forbidden."""
import ast,hashlib,importlib.util,json,subprocess
from pathlib import Path
import yaml
R=Path('/workspace/scratch/ee28969dc423');P=R/'evidence/depth2_repair_hosted';H=P/'history/original_hosted_route'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text())
def deny(*a,**k):raise AssertionError('No native process during review')
subprocess.Popen=deny
def fs(p):
 t=p.read_text();return {n.name:ast.get_source_segment(t,n) for n in ast.parse(t).body if isinstance(n,ast.FunctionDef)}
assert sha(P/'host_manifest.json')=='165e15e70acb476f09dac25ebe0319ff09abeccb1d0e4c094e4548fae36186c1'
m=read(P/'host_manifest.json')
assert m['checkpoint_source_commit']=='257c0f3883df06d542059037187ade6b0aff4a52'
for x in m['host_files']:
 p=P/x['path'];assert sha(p)==x['sha256'] and p.stat().st_size==x['bytes']
a,b=fs(H/'host_runner.py'),fs(P/'host_runner.py');assert a==b
c,d=fs(H/'restore.py'),fs(P/'restore.py');changed=[n for n in c if c[n]!=d[n]]
assert set(c)==set(d) and set(changed)=={'main','restore_file'}
for n in ['restore_runtime','download_artifact','member']:assert c[n]==d[n]
wf=(P/'workflow.yml.txt').read_text();owf=(H/'workflow.yml.txt').read_text()
assert wf==owf.replace('research/checkpoints/serotine24-same-tail-20261224/hosted-depth2-width2-31','research/checkpoints/serotine24-same-tail-20261224/hosted-depth2-width2-repair001')
w=yaml.safe_load(wf);assert w['permissions']=={'contents':'read','actions':'read'}
on=w.get('on',w.get(True));assert on['push']['branches']==['research/serotine24-depth2-width2-hosted-31-20261224']
steps=next(iter(w['jobs'].values()))['steps']
assert [s['id'] for s in steps if s.get('id','').startswith('stage')]==['stage%02d'%i for i in range(13)]
assert len([s for s in steps if s.get('uses','').startswith('actions/upload-artifact@')])==15
assert [s['id'] for s in steps if 'GH_TOKEN' in s.get('env',{})]==['restore']
old={(x['module'],x['role']):x for x in read(H/'input_byte_locators.json')['required_overlay_files']}
rows=read(P/'input_byte_locators.json')['required_overlay_files'];extra=read(P/'checkpoint_restore_map.json')['files']
assert len(rows)==206 and len(extra)==64
for x in rows:
 for k in ['expected_bytes','expected_sha256','locator']:assert x[k]==old[(x['module'],x['role'])][k]
allrows=rows+extra;assert len({x['destination'] for x in allrows})==270
for x in allrows:
 p=Path(x['destination']);assert p.is_file() and not p.is_symlink()
 assert p.stat().st_size==x['expected_bytes'] and sha(p)==x['expected_sha256'],str(p)
gp=R/'evidence/depth2_repair_gate/gate.py';s=importlib.util.spec_from_file_location('review_depth2_gate',gp);g=importlib.util.module_from_spec(s);s.loader.exec_module(g)
plan,config,snapshot=g.prepare()
assert not plan['blockers'] and len(snapshot['imports'])==103 and len(g.stage_specs(config))==13
assert {p:h for p,h in snapshot['files'].items() if '/native_runtime/' not in p}=={x['destination']:x['expected_sha256'] for x in allrows}
assert len(snapshot['files'])==298 and not Path(config['target']['object']).exists()
carrier=read(P/'artifact_inventory.json')['repair_carrier']
assert carrier['commit']==m['checkpoint_source_commit'] and carrier['sha256']=='deb8225a182bde92d1674a63a69b09224fae2a5f2dc2c02ec1de4bc569e8a074'
assert len(config['target']['endpoints'])==31 and len(config['target']['compile_endpoints'])==8
result={'status':'PASS','reviewer':'/root','native_processes_launched':0,'proof_credit':0,'manifest_sha256':sha(P/'host_manifest.json'),
 'source_sha256':m['source_sha256'],'controller_sha256':m['controller_sha256'],'carrier_commit':m['checkpoint_source_commit'],'carrier_sha256':carrier['sha256'],
 'independent_gate_review_sha256':m['independent_gate_review_sha256'],'unchanged_host_functions':list(a),'unchanged_runtime_restorer_functions':[n for n in c if c[n]==d[n]],
 'changed_restorer_functions':changed,'accepted_pairs':103,'nonruntime_restore_files':270,'runtime_pins':28,'actual_local_pinned_files':298,
 'strict_compile_summary_count':8,'new_theorem_audits':31,'native_stage_count':13,'new_object_absent':True,'old_rebuilds':0,'old_replays':0,
 'review_scope':'Exact source/control/transport and actual local input/runtime checks; not Lean acceptance. Original failed703e receipt and one-alias a364 repair remain pinned.',
 'workflow_scope':'Same original finite branch, isolated single workflow, exact activation SHA, readonly token only in restore,15 evidence uploads.',
 'fresh_host_checks_required':True,'active_scope_excludes':['V2continuation31','physical2','forced-inlet3','successor6']}
out=P/'hosted_review.json';data=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
if out.exists():assert out.read_bytes()==data
else:out.write_bytes(data)
print(json.dumps({'status':'PASS','review_sha256':sha(out),'review_bytes':len(data),'manifest_sha256':result['manifest_sha256'],'native_processes_launched':0},indent=2))

