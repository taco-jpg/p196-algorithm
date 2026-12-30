#!/usr/bin/env python3
"""Prepare the two remaining C369 targets without selecting its accepted first target."""
import ast,hashlib,json,os,pathlib,shutil
WORK=pathlib.Path(__file__).resolve().parent.parent
ROOT=WORK/'p196-root95-local3-repair-native150'
REPO=WORK/'p196-root95-local3-git149'
OLD=WORK/'p196-root95-local3-attempt149/r94-evidence'
PACKET=REPO/'research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c364-local148189-three'
REPAIR=WORK/'p196-root95-local3-repair149'
ORIGINAL=PACKET/'run_gate.py'
HELPERS=REPO/'research/checkpoints/serotine94-ten-seventeen-one-20261224/gate/run_gate.py'
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(b,w):
 g=pin(b);assert g['bytes']==w['bytes'] and g['sha256']==w['sha256'],(g,w)
 if w.get('blob') or w.get('git_blob'):assert g['git_blob']==w.get('git_blob',w.get('blob'))
 return g
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
def js(p,d):put(p,(json.dumps(d,indent=2)+'\n').encode())
def imports(s):return [x for line in s.splitlines() if line.startswith('import ') for x in line[7:].split()]
assert pin(ORIGINAL.read_bytes())['git_blob']=='32644a957cf0927f84571acf2e85bb130071a653'
manifest=json.loads((PACKET/'gate_manifest.json').read_text())
assert pin((PACKET/'gate_manifest.json').read_bytes())['git_blob']=='f7cc9fcd5eb2955cd72f7d4de9857e863e9b4a14'
provider_file=REPO/manifest['selected_original_provider']['pin']['path']
check(provider_file.read_bytes(),manifest['selected_original_provider']['pin'])
provider=json.loads(provider_file.read_text());assert len(provider['module_members'])==123
scheduler=json.loads((OLD/'dependency-scheduler.json').read_text())
assert scheduler['status']=='FAILED_WITH_PARTIAL_ACCEPTANCE' and scheduler['global_integrity_confirmed']
first=json.loads((OLD/'acceptance-ThreeTwelveNineOneGrowingIncoming.json').read_text())
assert first['same_object_preserved'] and first['accepted_dependency_rebuilds']==first['accepted_dependency_replays']==0
assert (OLD/'import-postcheck.json').exists()
assert not (ROOT/'execution').exists();ROOT.mkdir(exist_ok=True)
providers=[];records=[]
for row in provider['module_members']:
 out={'module':row['module']}
 for role in ['source','object']:
  p=OLD/row[role]['member'];b=p.read_bytes();out[role]=check(b,row[role])
  records.append({'module':row['module'],'role':role,'path':str(p),**out[role]})
 out['imports']=imports((OLD/row['source']['member']).read_text());providers.append(out)
fp={'module':first['module']}
for role,suffix,sub in [('source','.lean','sources'),('object','.olean','objects')]:
 p=OLD/'target-work'/sub/(first['module'].replace('.','/')+suffix)
 fp[role]=check(p.read_bytes(),first[role]);records.append({'module':first['module'],'role':role,'path':str(p),**fp[role]})
fp['imports']=imports(pathlib.Path(records[-2]['path']).read_text());providers.append(fp)
assert len(providers)==124 and len({p['module'] for p in providers})==124
assert fp['object']['git_blob']=='bac8a43a4741eccbbafd8ccf3d0f8d1a6aebae82'
known={r['module'] for r in providers}
assert all(i in known or i in ['Lean','Std','Init'] for p in providers for i in p['imports'])
targets=[];checks=[]
for i,old_target in enumerate(manifest['targets'][1:]):
 t=json.loads(json.dumps(old_target));b=(REPAIR/'TwelveEighteenZeroSmallFourthExclusion.lean.txt').read_bytes() if i==0 else (REPO/t['source']['path']).read_bytes()
 audit=(REPO/t['audit']['path']).read_bytes();check(audit,t['audit'])
 if i==0:assert pin(b)['git_blob']=='8011dde0751283b6cb766c501de7b8ffba667ff4'
 else:check(b,t['source'])
 assert imports(b.decode())==t['imports']
 for ep in t['interfaces']:
  assert ep['complete_source_header'] in b.decode(),ep['public_endpoint']
  assert ''.join(ep['complete_public_type'].split()) in ''.join(audit.decode().split()),ep['public_endpoint']
  assert ''.join(ep['ordered_application'].split()) in ''.join(audit.decode().split()),ep['public_endpoint']
  checks.append({'endpoint':ep['public_endpoint'],'full_source_header_literal':True,'full_imported_type_whitespace_normalized_literal':True,'all_caller_arguments_in_order':True})
 t['original_source']=t['source'];t['source']=pin(b);t['audit']=pin(audit)
 t['source_file']='sources/'+t['name']+'.lean.txt';t['audit_file']='audits/'+t['name']+'.lean.txt'
 put(ROOT/t['source_file'],b);put(ROOT/t['audit_file'],audit);targets.append(t)
runtime=(WORK/'p196-root95-native-rsg-149/runtime_manifest.json').read_bytes();put(ROOT/'runtime_manifest.json',runtime)
new={'schema':'p196-root95-c369-two-target-repair-v1','execution_backend':'local','github_run_id':None,'github_job_id':None,'remote_ref':None,'original_source_commit':'1ce9da9cf063584d7947a3a33628f3c7bf1a25a4','original_controller':pin(ORIGINAL.read_bytes()),'original_manifest':pin((PACKET/'gate_manifest.json').read_bytes()),'original_attempt_custody':'3c99ffbb3d107ef2771f65a5b577a7102638bbbc','original_partial_acceptance':first,'providers':providers,'provider_records':records,'targets':targets,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'runtime_manifest':pin(runtime),'runtime':manifest['runtime'],'limits':{'address_space_bytes':8*1024**3,'stack_bytes':64*1024**2,'cpu_seconds':1200,'wall_seconds':1200,'threads':1},'repair_review':None,'accepted_provider_compilations':0,'accepted_provider_replays':0,'newly_accepted_first_target_selected_again':False,'gate_qualification':'New isolated two-target adapter. Original C369 run/save/sha/audit_axioms bodies are copied literally; compile/replay/full-audit limits and strict flags remain original. Full original C369 binding/bootstrap/first native attempt is preserved separately. Original two target audits and last source remain literal. The first target is a four-site proof-only repair.'}
js(ROOT/'NATIVE_MANIFEST.json',new);js(ROOT/'SOURCE_API_BINDING.json',{'status':'EXACT_UNCHANGED_PUBLIC_API','checks':checks,'endpoint_count':len(checks),'repair_source':targets[0]['source'],'last_source':targets[1]['source'],'native_calls':0})
source=HELPERS.read_text();assert pin(HELPERS.read_bytes())['git_blob']=='47e9eab429249aa7b66bebe66998fd43ad1d277c';lines=source.splitlines(keepends=True);wanted=['sha','save','run','audit_axioms'];body={n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(source).body if isinstance(n,ast.FunctionDef) and n.name in wanted};assert set(body)==set(wanted)
header='''#!/usr/bin/env python3
import hashlib,json,os,pathlib,re,resource,shutil,signal,subprocess,sys,time
ROOT=pathlib.Path(__file__).resolve().parent
MANIFEST=json.loads((ROOT/'NATIVE_MANIFEST.json').read_text())
BASE=ROOT/'execution'/'durable'
OUT=ROOT/'execution'/'evidence'
ALLOWED={'propext','Classical.choice','Quot.sound'}
'''
footer=(WORK/'p196-root95-native-preparation150/local3_repair_runner_body.py').read_text()
driver=header+'\n\n'.join(body[n] for n in wanted)+'\n\n'+footer
put(ROOT/'run_repair.py',driver.encode());put(ROOT/'ORIGINAL_CONTROLLER_FUNCTIONS.json',(json.dumps({'source':pin(HELPERS.read_bytes()),'wrapper_controller':pin(ORIGINAL.read_bytes()),'functions':{n:pin(body[n].encode()) for n in wanted}},indent=2)+'\n').encode())
put(ROOT/'build_local3_repair.py',pathlib.Path(__file__).read_bytes());put(ROOT/'local3_repair_runner_body.py',footer.encode())
print(json.dumps({'root':str(ROOT),'providers':len(providers),'roles':len(records),'targets':[t['module'] for t in targets],'api_checks':len(checks),'native_calls':0}))
