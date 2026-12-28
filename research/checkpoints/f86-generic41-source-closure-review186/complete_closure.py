from pathlib import Path
import json,hashlib,re
root=Path('/workspace/scratch/root516-generic-interior-closure-review186');root.mkdir(exist_ok=True)
mp=Path('/workspace/scratch/uniform-fourteen-interior-generic-dependency183/FINAL_DEPENDENCY_INTAKE.json')
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
d=json.loads(mp.read_bytes());nodes={n['module']:n for n in d['nodes']};checks=[]
r={'schema':186,'status':'RUNNING','failed_previous_selector':'Accepted source origin UniformNineEntry','previous_exec_chunk':'bc9469','previous_completed_prefix_checks':103,'previous_prefix_rerun':False,'checks':checks,'native_runs':0,'source_changes':0,'accepted_stage_replays':0,'P196':'UNDECIDED'}
def save():(root/'ROOT_CLOSURE_REVIEW.json').write_text(json.dumps(r,indent=2)+'\n')
def check(n,v):
 checks.append({'name':n,'pass':bool(v)});save()
 if not v:raise AssertionError(n)
baseline=json.loads(Path(d['baseline_path']).read_bytes());by={x['module']:x for x in baseline['objects']}
def accepted_origin(n):
 if any(x.get('source_binding')==n['source_binding'] for x in n['accepted_receipt_origins']):return True
 saved=n.get('saved_native_report')
 if not saved:return False
 raw=Path(saved['path']).read_bytes()
 if fp(raw)!=saved['binding']:return False
 receipt=json.loads(raw)
 if receipt.get('source')==n['source_binding']:
  if receipt.get('object')==n['accepted_object'] and any(x.get('module')==n['module'] and x.get('binding')==n['accepted_object'] for x in n['accepted_receipt_origins']):return True
  return any(x.get('registry_row',{}).get('module')==n['module'] and x.get('registry_row',{}).get('binding')==n['accepted_object'] and {k:x.get('evidence_row',{}).get('source',{}).get(k) for k in ['bytes','sha256','git_blob_sha1','mode']}==n['source_binding'] for x in n['accepted_receipt_origins'])
 src=[]
 if isinstance(receipt.get('source'),dict):src.append(receipt['source'])
 if isinstance(receipt.get('sources'),dict):src.extend(x for x in receipt['sources'].values() if isinstance(x,dict))
 return any(x.get('binding')==n['source_binding'] and Path(x.get('relative_path',x.get('path',''))).name==n['module']+'.lean' for x in src) and bool(n['accepted_receipt_origins'])
names=list(nodes);start=names.index('UniformNineEntry')
check('Corrected accepted source origin UniformNineEntry',accepted_origin(nodes[names[start]]))
for name in names[start+1:]:
 n=nodes[name]
 check('Prior accepted object '+name,name in by and n['accepted_object']==by[name]['binding'])
 if name=='P196.Foundations.LychrelDigitSums':
  check('Accepted Foundation leaf',n['accepted_object']['sha256']=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4' and n['source_imports']==[]);continue
 raw=Path(n['source_path']).read_bytes();check('Current exact source '+name,fp(raw)==n['source_binding'])
 check('Actual source imports '+name,re.findall(r'^import\s+([^\r\n]+)',raw.decode(),re.M)==n['source_imports'])
 check('Accepted source origin '+name,accepted_origin(n))
reached=set()
def visit(n):
 if n in reached:return
 check('Closed project import '+n,n in nodes);reached.add(n)
 for dep in nodes[n]['source_imports']:visit(dep)
for name in d['target_source_imports']:visit(name)
check('Reachable set exact without unused object',reached==set(nodes))
check('Generic root imports only accepted generic return',d['target_source_imports']==['EightSeventeenFourteenMatchedReturn'])
check('No unaccepted actual companion',not d['actual_companion_modules_in_closure'] and 'SeventeenOneU26OneFourteenMatchedReturn' not in nodes)
check('Exact selected object bytes',sum(n['accepted_object']['bytes'] for n in nodes.values())==d['total_project_object_bytes']==84101048)
check('No unresolved dependency',d['unresolved']==[] and d['unresolved_edges']==[])
r.update(status='PASS_CURRENT_GENERIC41_SOURCE_IMPORT_CLOSURE',manifest_binding=fp(mp.read_bytes()),project_object_count=41,object_bytes=84101048,current_passed=len(checks),inherited_prefix_passed=103,qualification='Exact source import closure only. Prior native receipts are reused; target still requires its own compile, replay and complete literal audit.');save()
print(json.dumps({'status':r['status'],'current_checks':len(checks),'previous_prefix_reused':103,'native_runs':0}))
