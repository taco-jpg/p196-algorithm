from pathlib import Path
import ast,difflib,hashlib,json,re
r=Path('evidence/future5_controls_v2')
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def funcs(p):
 text=p.read_text(); lines=text.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
shared=funcs(r/'binding_functions.py')
rows=[]
for key,expected in [('physical','d0f383783fa5abe27c878438759a26281594a26df43b79332f4199fbd7fb482d'),('forced','5779e511a746b63e819c606b1c91c9ea27eeadb5c9b7f6b82ad5e918883c0e34')]:
 gate=r/key/'gate.py'; assert sha(gate)==expected
 actual=funcs(gate)
 assert all(actual[n]==t for n,t in shared.items())
 asm=read(r/key/'source_manifest.json')
 for x in asm['bound_files']:
  assert sha(x['path'])==x['sha256'] and Path(x['path']).stat().st_size==x['bytes']
 src=Path(asm['source']).read_text()
 headers=re.findall(r'(?m)^theorem[\s\S]*?:=\s*by',src)
 assert headers==asm['theorem_headers'] and len(headers)==len(asm['endpoints'])
 if key=='forced':
  old=Path(asm['original_source']['path']).read_text()
  repaired=old.replace('  by_contra hnone\n','  apply Classical.byContradiction\n  intro hnone\n').replace('    by_contra hne\n','    apply Classical.byContradiction\n    intro hne\n')
  assert repaired==src
  assert headers==re.findall(r'(?m)^theorem[\s\S]*?:=\s*by',old)
  rev=read(asm['repair_review']['path'])
  assert rev['original_source_sha256']==sha(asm['original_source']['path']) and rev['repaired_source_sha256']==sha(asm['source'])
  assert rev['actual_old_or_new_forced3_compile_attempt'] is False
 review=r/key/'delta_review.json'; reviewed=read(review)
 assert reviewed['status']=='PASS' and reviewed['controller_sha256']==expected
 rows.append({'capsule':key,'controller_sha256':expected,'source_sha256':sha(asm['source']),'independent_full_binding_review_sha256':sha(review),'typed_audit_sha256':sha(asm['typed_audit']['path']),'endpoint_count':len(headers)})
report={'schema':'p196-root-future5-new-source-guard-review-v1','status':'PASS_EXACT_NEW_GUARD_AND_PROSPECTIVE_TWO_SITE_REPAIR_BINDING','reviewer':'researcher24/root','binding_functions_sha256':sha(r/'binding_functions.py'),'capsules':rows,'new_native_processes':0,'full_host_prepare_performed':False,'proof_acceptance':False,'reviews_reused':['physical fullsource c273','forced originalsource87f7','prospective two-site source review8cd8','child newcontrollers a564/673f'],'findings':['Every actual new controller contains exactly the reviewed shared source/acceptance guards.','All bound small source/history/review/audit bodies match their frozen identities.','Repaired forced source4c764 is exactly the two Classical.byContradiction proof-body substitutions; all three full theorem headers remain unchanged.','The explicit source-validation code binds each typed imported example header to the corresponding unchanged theorem statement.','Original width2 acceptance is reused; this report does not reexecute its validator, prior proof or new module.','Fresh-host restoration, six actual stages and actual result acceptance remain required.'],'old_lost_controller_hashes_not_recreated':True,'P196':'UNRESOLVED'}
out=r/'root_source_guard_review.json';out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'sha256':sha(out),'bytes':out.stat().st_size,'status':report['status']}))
