from pathlib import Path
from decimal import Decimal
import json,hashlib,shutil,gzip,base64
B=Path(__file__).resolve().parent;P=B/'packet'
def read(p):return json.loads(Path(p).read_text())
def fp_bytes(d):return {'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest(),'mode':'100644'}
def fp(p):return fp_bytes(Path(p).read_bytes())
def put(n,x):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2)+'\n')
r=read(B/'target_02/RUN.json');assert r['status']=='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT'
assert len(r['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in r['stages'])
assert r['processes_started']==r['launch_attempts']==3 and r['prior_same_theorem_attempts']==1
assert set(r['axioms'])<= {'Classical.choice','Quot.sound','propext'}
assert r['input_scope']['total_input_objects']==69 and all(s['postcheck']==r['input_scope'] for s in r['stages'])
module=r['module'];work=B/'target_02';obj=B/'objects'/(module.replace('.','/')+'.olean')
assert fp(obj)==r['object'] and all(s['object']==r['object'] for s in r['stages'])
assert fp(work/(module.replace('.','/')+'.lean'))==r['source'] and fp(work/'FullTypeAudit.lean')==r['audit']
assert fp(B/'RUN_TARGET_LOCAL.py')==r['wrapper'] and fp(B/'FIVE_LOCAL_AUTHORITY.json')==r['authority']
budget=read(B/'SAME_THEOREM_COST_LEDGER.json');total=Decimal(budget['prior_recorded_wall_seconds'])+sum((Decimal(str(s['seconds'])) for s in r['stages']),Decimal(0))
assert total==Decimal(r['same_theorem_cumulative_recorded_wall_seconds']) and total<=Decimal(budget['total_wall_ceiling_seconds'])
assert Decimal(r['same_theorem_remaining_recorded_wall_seconds'])==Decimal(budget['total_wall_ceiling_seconds'])-total
for s in r['stages']:
 assert fp(work/(s['stage']+'.log'))==s['log'] and fp(work/(s['stage']+'.resource.json'))==s['resource']
 actual=read(work/(s['stage']+'.resource.json'));eff=s['effective_limits']
 assert actual['cpu']==[eff['cpu_seconds']]*2 and actual['memory']==[8589934592]*2 and actual['stack']==[67108864]*2
 assert len(actual['affinity'])==1 and actual['stdout_regular_append'] and 0<eff['cpu_seconds']<=1200 and 0<eff['wall_seconds']<=1200
P.mkdir(exist_ok=False);binary=[]
for p in sorted(B.rglob('*')):
 if not p.is_file() or P in p.parents or B/'objects' in p.parents or p.name=='PACKET_MANIFEST.json':continue
 rel=str(p.relative_to(B));d=p.read_bytes()
 try:d.decode('utf-8')
 except UnicodeDecodeError:
  dest='derived_binary/'+rel+'.base64.txt';q=P/dest;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(base64.b64encode(d).decode()+'\n');binary.append({'original':rel,'binding':fp_bytes(d),'encoding':'base64','file':dest});continue
 q=P/rel;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(d);assert fp(q)==fp(p)
raw=obj.read_bytes();encoded=base64.b64encode(gzip.compress(raw,compresslevel=9,mtime=0)).decode();segments=[]
for n,start in enumerate(range(0,len(encoded),200000)):
 name=f'object_segments/part-{n:04d}.txt';p=P/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(encoded[start:start+200000]+'\n');segments.append({'file':name,'binding':fp(p)})
restored=gzip.decompress(base64.b64decode(''.join((P/x['file']).read_text().strip() for x in segments)));assert restored==raw
put('OBJECT_ENCODING.json',{'module':module,'object':r['object'],'encoding':'gzip-mtime0-level9/base64','segments':segments,'lossless_inverse_verified':True})
put('DERIVED_BINARY_ENCODING.json',{'files':binary,'lossless':True})
put('FULL_RESULT.json',{'schema':1,'status':'PASS_ORIGINAL17_TEN_MIRROR_FULL_COMPILE_REPLAY_LITERAL_AUDIT','candidate':'18902ecd4bdc54e61cb8e49be3a6d71838a5295f','original_candidate':'2c8c25630d2917e10804a59fbc71ec21cd864eef','prelaunch':'865668b7b64fb2353a427184675e4d0e8f33d82b','failed_prior':'a8932a30aa54d7bf4022371a21d80b3da5ed7967','genuine_focused_review':'5f0841e5bba9a75575cde740c4fe8e70bd1efdf1','genuine_readback':'775c5700ffd6ee735b0a8ffc566d859383d803a8','original_genuine_review':'fc2d00d40fed63ec024b4746e91560c8c8e98b04','module':module,'source':r['source'],'literal_audit':r['audit'],'object':r['object'],'stages':r['stages'],'axioms':r['axioms'],'original_arguments':17,'original_premises':14,'original_conclusion_implications':5,'all22_headers_unchanged':True,'entire_public_declaration_unchanged':True,'single_private_change':'Additional simp only [Nat.add_zero] at he before the existing reverse rewrite in mirror_future22_exclusion.','exact_input_objects':69,'accepted_predecessor_reruns':0,'same_theorem_attempts':2,'same_theorem_total_processes':4,'same_theorem_cumulative_recorded_wall_seconds':str(total),'same_theorem_remaining_wall_seconds':r['same_theorem_remaining_recorded_wall_seconds'],'separate_active_cleanup_cpu':'UNKNOWN; actual immutable wrapper records combined process-wall only. No invented zeros.','object_losslessly_preserved':True,'full5145_equivalence':False,'native_pool_admission_claim':False,'whole_case_closure_claim':False,'P196':'UNDECIDED'})
manifest={str(p.relative_to(P)):fp(p) for p in sorted(P.rglob('*')) if p.is_file()}
(B/'PACKET_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':'PASS_SEALED_FULL_TEN_MIRROR','files':len(manifest),'bytes':sum(v['bytes'] for v in manifest.values()),'object':r['object'],'stages_seconds':[s['seconds'] for s in r['stages']],'cumulative_seconds':str(total),'remaining_seconds':r['same_theorem_remaining_recorded_wall_seconds']}))
