from pathlib import Path
import json,hashlib,re
manifest=Path('/workspace/scratch/uniform-fourteen-interior-generic-dependency183/FINAL_DEPENDENCY_INTAKE.json')
out=Path('/workspace/scratch/root468-generic-interior-closure-review185')
out.mkdir(exist_ok=True)
d=json.loads(manifest.read_bytes());checks=[]
def check(n,v):
 checks.append({'name':n,'pass':bool(v)})
 if not v:raise AssertionError(n)
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
baseline=json.loads(Path(d['baseline_path']).read_bytes());by={x['module']:x for x in baseline['objects']}
nodes={n['module']:n for n in d['nodes']}
check('No duplicate module',len(nodes)==len(d['nodes'])==41)
check('Exact closure declared',sorted(nodes)==sorted(d['closed_project_modules']))
for name,n in nodes.items():
 check('Prior accepted object '+name,name in by and n['accepted_object']==by[name]['binding'])
 if name=='P196.Foundations.LychrelDigitSums':
  check('Accepted Foundation leaf',n['accepted_object']['sha256']=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4' and n['source_imports']==[])
  continue
 raw=Path(n['source_path']).read_bytes();check('Current exact source '+name,fp(raw)==n['source_binding'])
 imports=re.findall(r'^import\s+([^\r\n]+)',raw.decode(),re.M)
 check('Actual source imports '+name,imports==n['source_imports'])
 check('Accepted source origin '+name,any(x.get('source_binding')==n['source_binding'] for x in n['accepted_receipt_origins']))
 reached=set()
def visit(n):
 if n in reached:return
 check('Closed project import '+n,n in nodes)
 reached.add(n)
 for dep in nodes[n]['source_imports']:visit(dep)
for name in d['target_source_imports']:visit(name)
check('Reachable set exact and no unused object',reached==set(nodes))
check('Generic root imports only accepted generic return',d['target_source_imports']==['EightSeventeenFourteenMatchedReturn'])
check('No unaccepted actual companion',not d['actual_companion_modules_in_closure'] and 'SeventeenOneU26OneFourteenMatchedReturn' not in nodes)
check('Exact selected object bytes',sum(n['accepted_object']['bytes'] for n in nodes.values())==d['total_project_object_bytes']==84101048)
check('No unresolved dependency',d['unresolved']==[] and d['unresolved_edges']==[])
report={'schema':1,'status':'PASS_CURRENT_GENERIC41_SOURCE_IMPORT_CLOSURE','checks':checks,'project_object_count':41,'object_bytes':84101048,'manifest_binding':fp(manifest.read_bytes()),'native_runs':0,'old_source_suite_runs':0,'qualification':'Exact current source import graph and inherited accepted-object identities. Native receipts are reused, not replayed; the new target still needs its own compilation, replay and full literal audit.','P196':'UNDECIDED'}
(out/'ROOT_CLOSURE_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'native_runs':0}),flush=True)
