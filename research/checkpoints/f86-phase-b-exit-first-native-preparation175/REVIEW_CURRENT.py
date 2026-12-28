from pathlib import Path
import json,hashlib,stat,ast,re
p=Path(__file__).resolve().parent

def j(x):return json.loads(x.read_text())
def pin(x):
 x=Path(x);n=x.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with x.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b);g.update(b)
 return {'bytes':n,'sha256':h.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
i=j(p/'INPUT_BINDINGS.json');old=j(p/'reference/PARENT_INPUT_BINDINGS.json');d=j(p/'RUNNER_DELTA.json');r=(p/'verify_three_stages.py').read_text();z=r
for a in reversed(d['groups']):assert z.count(a['after'])==a['count'];z=z.replace(a['after'],a['before'])
assert z==(p/'reference/PARENT_RUNNER.py').read_text() and len(d['groups'])==16
assert i['runtime_and_standard']==old['runtime_and_standard'] and len(i['objects'])==99 and len(i['sources'])==2
for row in i['objects']:assert pin(row['path'])==row['binding'] and stat.S_IMODE(Path(row['path']).stat().st_mode)==row['permissions']
for row in i['runtime_and_standard']:assert pin(row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and stat.S_IMODE(Path(row['path']).stat().st_mode)==row['permissions']
for row in i['sources'].values():assert pin(row['path'])==row['binding'] and stat.S_IMODE(Path(row['path']).stat().st_mode)==row['permissions']
review=j(p/'source_review/INDEPENDENT_SOURCE_REVIEW.json');assert review['status']=='PASS_UNCOMPILED' and review['public_arity']==19 and not review['compiled']
specs=next(ast.literal_eval(x.value) for x in ast.parse(r).body if isinstance(x,ast.Assign) and any(isinstance(y,ast.Name) and y.id=='component_specs' for y in x.targets))
for name,sk,ak,sn,an in specs:
 for key,expected in [(sk,['P196.Research.'+name+'.'+n for n in sn]),(ak,an)]:
  s=Path(i['sources'][key]['path']).read_text();ns=re.findall(r'^namespace (\S+)',s,re.M);qn=re.findall(r'^#print axioms (\S+)',s,re.M);actual=[n if '.' in n else (ns[0]+'.' if ns else '')+n for n in qn];assert actual==expected
  assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s)
assert not (p/'objects/EightSeventeenExitPorts.olean').exists() and not (p/'ACTIVATION_CONSUMED.json').exists()
report={'schema':1,'status':'PASS_ROOT_CURRENT_CONTROL_REVIEW','objects':99,'runtime1476':True,'sources':i['sources'],'root_source':'02f3e333f11766a3a210bb6a4f2f98a521c0224f','genuine_peer':'bb78e9198788cbd40a30e97f3c7b5c56f4e0e7c4','peer_readback':'4ccda4602adb94b62da5cdfd003c955afb11a9e8','whole_runner_inverse_groups':16,'actual_source_and_audit_query_names_exact':True,'new_component_prior_seconds':'0','parent_and_parallel_costs_separate':True,'native_runs':0,'P196':'UNDECIDED'}
(p/'CURRENT_CONTROL_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'status':report['status'],'physical_objects':99,'runtime':1476,'sources':2,'groups':16}))
