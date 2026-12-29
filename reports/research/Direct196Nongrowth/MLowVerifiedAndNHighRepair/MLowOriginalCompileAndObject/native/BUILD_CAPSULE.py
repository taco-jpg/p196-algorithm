import base64,hashlib,json,zlib
from pathlib import Path
R=Path(__file__).resolve().parent
P=R/'publication';P.mkdir(exist_ok=True)
I=R/'publication-index';I.mkdir(exist_ok=True)
def pin(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(p,d):p.write_text(json.dumps(d,indent=2)+'\n')
result=json.loads((R/'RESULT.json').read_text());assert result['status']=='FAILED_REPLAY_LIMIT'
plan=json.loads((R/'PLAN.json').read_text());rows=[]
def add(path,local):rows.append({'path':path,'local_file':str(local),**pin(local)})
for name in ['INPUT.json','PLAN.json','MATERIALIZATION.json','RESULT.json','NATIVE_ATTEMPT_STARTED.json','RUN.py','PREPARE_NATIVE.py','FROZEN_CONSTRUCTION_INPUT.json','BUILD_CAPSULE.py']:
 add('native/'+name,R/name)
for name in ['1-compile.stdout','1-compile.stderr','2-same_object_default_kernel_replay.stdout','2-same_object_default_kernel_replay.stderr','3-imported_full_audit.stdout','3-imported_full_audit.stderr']:
 if (R/'logs'/name).exists():add('logs/'+name,R/'logs'/name)
for key in ['source','audit']:
 p=Path(plan['selected'][key]['path']);add(str(p.relative_to(R)),p)
objects=[]
for kind,v in result['outputs'].items():
 p=Path(v['path']);raw=p.read_bytes();assert pin(p)['sha256']==v['sha256']
 encoded=base64.b64encode(zlib.compress(raw,9)).decode();parts=[]
 for j,start in enumerate(range(0,len(encoded),175000)):
  name='objects/'+p.name+'.zlib.b64.part'+str(j).zfill(3);q=P/name;q.parent.mkdir(exist_ok=True);q.write_text(encoded[start:start+175000]);add(name,q);parts.append({'path':name,**pin(q)})
 assert zlib.decompress(base64.b64decode(''.join((P/x['path']).read_text()for x in parts)))==raw
 objects.append({'kind':kind,'decoded_path':str(p.relative_to(R/'objects')),'decoded_pin':pin(p),'encoding':'zlib-base64-concatenated','parts':parts})
save(P/'OBJECTS.json',{'schema':'p196-exact-object-encoding-v1','objects':objects,'roundtrip_verified':True,'native_replays':0})
add('OBJECTS.json',P/'OBJECTS.json')
save(P/'DEPENDENCY_BINDING.json',{'accepted_closure':plan['accepted_closure'],'accepted_Prefix_object':'7bbdf87ad28a1040ac59b71a319a946d139d7ad0','prior_physical_commit':'409000c688ddd242cc4981a3fe6d619efd4e960f','native_replays':0,'note':'Exact accepted dependencies remain in prior physical checkpoint ancestry; this capsule encodes new target objects only.'})
add('DEPENDENCY_BINDING.json',P/'DEPENDENCY_BINDING.json')
add('DECODE_OBJECTS.py',P/'DECODE_OBJECTS.py')
save(I/'LOCAL_MEMBERS.json',{'schema':'p196-local-physical-members-v1','module':plan['module'],'files':rows,'member_count':len(rows),'source':plan['selected']['source'],'audit':plan['selected']['audit'],'result':pin(R/'RESULT.json'),'status':result['status'],'full_arities':[5,12],'acceptance':'NOT_ACCEPTED_COMPILE_PASS_KERNEL_TIMEOUT_AUDIT_NOT_RUN','omitted_stages':['imported_full_audit never launched'],'remaining_active_seconds':300-result['active_seconds'],'active_seconds':result['active_seconds'],'cleanup_seconds':result['cleanup_seconds'],'operator':370,'holder':370,'claim':plan['claim'],'accepted_provider_executions':0,'encoding':objects})
print(json.dumps({'members':len(rows),'encoded_parts':sum(len(o['parts'])for o in objects),'index':str(I/'LOCAL_MEMBERS.json'),'result':pin(R/'RESULT.json'),'active_seconds':result['active_seconds']},indent=2))
