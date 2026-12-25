from pathlib import Path
import hashlib,json,re
BASE=Path('/workspace/scratch/ffba608bf883')
OUT=BASE/'provenance/phase15_tail_head_candidate'
def sha(b):return hashlib.sha256(b).hexdigest()
def dump(p,x):
 p=OUT/p;p.parent.mkdir(parents=True,exist_ok=True)
 p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
 return sha(p.read_bytes())
modules=[
 ('RootEightPhaseFourteenSecondHead',
 ['UniformCapLeftTailDynamics.PhaseFourteenSecondHead.phase14_second_head_bound']),
 ('RootEightPhaseFifteenTailHead',
 ['UniformCapLeftTailDynamics.returning_phase15_trace_tail_head_bound',
  'UniformCapLeftTailDynamics.returning_phase12_two_phase15_tail_head'])]
rows=[]
for name,eps in modules:
 p=OUT/(name+'.lean');s=p.read_text();b=p.read_bytes()
 imports=re.findall(r'^import\s+(\S+)',s,re.M)
 printed=re.findall(r'^#print axioms\s+(\S+)',s,re.M)
 assert printed==[x.rsplit('.',1)[1] for x in eps]
 assert not re.search(r'\b(sorry|admit|native_decide|by_contra|conv_lhs)\b',s)
 rows.append({'module':'P196.UniformCapLeftTailDynamics.'+name,
  'source_path':p.name,'source_sha256':sha(b),'source_bytes':len(b),
  'imports':imports,'endpoints':eps,'status':'SOURCE_ONLY_REVIEW_PENDING'})
receipts=json.loads((BASE/'provenance/completion25_original_stdout/receipts.json').read_text())
gate=next(r for r in receipts if r['path']=='new_target_gate/receipt.json')
assert gate['sha256']=='4ee7b304f1bf6d5a0651e22963a1ce995709fff1eeb2a70ff0a06e1d21482fc5'
deps=[]
for name,path,pin,status in [
 ('RootEightPhaseFourteenPrefix','/tmp/p196_completion25_terminal_51714347724/extracted_metadata/lean/P196/UniformCapLeftTailDynamics/RootEightPhaseFourteenPrefix.lean','063d65b53644fe57fe41b0aa98fea59dca58783e482e2a7a20ded17f2c5472e4','ACCEPTED_COMPLETION25'),
 ('RootEightPhaseTwelvePhysical','/tmp/p196_completion25_terminal_51714347724/extracted_metadata/lean/P196/UniformCapLeftTailDynamics/RootEightPhaseTwelvePhysical.lean','e287c10800a2315ee62343a1ea27f8fbf59322c25b89cc90149d52ad263477bb','ACCEPTED_COMPLETION25'),
 ('RootEightPhaseSixteenPhysical','/tmp/p196_completion25_source_preparation/frozen/source_text/P196/UniformCapLeftTailDynamics/RootEightPhaseSixteenPhysical.lean.txt','f4e079853cd3013b0646cc0761e96f8ae3e1a7e3ce9113e04b19f363d5948c8e','PENDING_AFTER_COMPLETION25_BLOCKED'),
 ('RootEightPhaseFourteenEnds','/tmp/p196_completion25_root_repairs/RootEightPhaseFourteenEnds.lean','10a5b3ff8d32a7f305353e9406da0ee63eda2910f41b2ce311c1263ebe8a0399','PENDING_REVIEWED_COMPLETION25_SUCCESSOR')]:
 p=Path(path);b=p.read_bytes();assert sha(b)==pin,(name,sha(b))
 d=OUT/'dependency_sources'/(name+'.lean.txt');d.parent.mkdir(exist_ok=True);d.write_bytes(b)
 rec={'module':'P196.UniformCapLeftTailDynamics.'+name,'source_sha256':pin,'source_bytes':len(b),'status':status,'snapshot':str(d.relative_to(OUT))}
 if status.startswith('ACCEPTED'):
  original=next(r for r in receipts if r['data'].get('module')==rec['module'])
  assert original['data']['passed'] is True and original['data']['source_sha256']==pin
  t=next(t for t in gate['data']['targets'] if t['module']==rec['module'])
  assert t['status']=='PASSED' and t['source_sha256']==pin
  rec.update({'original_receipt_sha256':original['sha256'],'accepted_object_sha256':t['object_sha256'],'imported_endpoint_audit_log_sha256':t['imported_endpoint_audit']['log_sha256'],'run':51714347724,'job':159865672109})
  rr=OUT/'original_acceptance_receipts'/(name+'.json');rr.parent.mkdir(exist_ok=True);rr.write_text(original['raw'])
  assert sha(rr.read_bytes())==original['sha256']
 deps.append(rec)
binding=dump('dependency_bindings.json',{'modules':deps,'original_gate_sha256':gate['sha256'],'object_bytes_opened':False})
manifest={'schema':'p196-phase15-tail-head-source-only/v1','status':'SOURCE_COMPLETE_INDEPENDENT_REVIEW_PENDING','module_count':2,'endpoint_count':3,'modules':rows,'dependency_bindings_sha256':binding,'scope':'SAME Q, V, physical Q15=11::B and complete phase14 map; B nonempty follows from the original phase16--18 terminal alternatives. Necessary B head bound14, with B head14 implying V head2.','completion26_selected':False,'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'p196_decided':False}
mh=dump('manifest.json',manifest)
rh=dump('registry.json',{'modules':[{'module':x['module'],'endpoints':x['endpoints']} for x in rows]})
vh=dump('source_validation.json',{'status':'PASS_SOURCE_DATA_ONLY','module_count':2,'endpoint_count':3,'manifest_sha256':mh,'registry_sha256':rh,'dependency_bindings_sha256':binding,'unchanged_dependency_source_pins':True,'no_object_bytes_read':True,'compiler_calls':0,'checker_calls':0,'numeric_queries':0})
print(json.dumps({'modules':rows,'manifest_sha256':mh,'registry_sha256':rh,'validation_sha256':vh,'bindings_sha256':binding}))
