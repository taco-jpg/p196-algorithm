from pathlib import Path
import base64,hashlib,json
B=Path(__file__).resolve().parent
def identity(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
for task,worker,prior in [('foundation48-native','run_foundation48.py','739266212170b80806064b56df28cfa81495019e')]:
 t=B/task;result=json.loads((t/'NATIVE_RESULT.json').read_text());plan=json.loads((t/'NATIVE_PLAN.json').read_text())
 files={}
 def add(name,path,binary=False):
  b=path.read_bytes();files[name]=dict(**identity(b),encoding='base64' if binary else 'utf-8',content=base64.b64encode(b).decode() if binary else b.decode())
 for p in sorted(t.glob('*.json')):add(p.name,p)
 for folder in ['attempts','sources']:
  for p in sorted((t/folder).rglob('*')):
   if p.is_file():add(str(p.relative_to(t)),p)
 for p in sorted((t/'sources').rglob('*.lean')):
  rel=p.relative_to(t/'sources')
  for ext in ['.olean','.ilean']:
   q=t/'objects'/rel.with_suffix(ext)
   if q.exists():add(str(q.relative_to(t)),q,True)
 add('context/EXACT38_INVENTORY.json',B/'exact38/EXACT38_INVENTORY.json')
 add('context/RESTORATION_RECEIPT.json',B/'RESTORATION_RECEIPT.json')
 add('worker/'+worker,B/worker)
 add('worker/pack_native_evidence.py',Path(__file__).resolve())
 packet=dict(schema='p196-manager365-scoped-native-evidence-v1',task=task,status=result['status']+'_ORIGINAL_FAILURE_PRESERVED_NO_ACCEPTANCE',prior_plan=prior,source_preserved=True,resource_policy='180active seconds per new module including failures;8GiBAS/3GiBsampled groupRSS/5cleanup; no accepted-support reruns',scope=plan.get('scope',plan.get('config',{}).get('scope')),native_calls=result['native_calls'],P196='UNDECIDED',whole_branch_closures=0,independent_evidence_review='PENDING',runtime='Exact restored Runtime36; no R95 equality asserted',reset_qualification='Compile reached the frozen per-module aggregate wall budget; no source theorem output or native acceptance. All actual original records and any partial objects are retained; no retry is authorized by this packet.',files=files,file_count=len(files))
 body=(json.dumps(packet,indent=2)+'\n').encode();out=B/(task.upper().replace('-','_')+'_EVIDENCE.json');out.write_bytes(body)
 print(json.dumps(dict(task=task,path=str(out),members=len(files),**identity(body),binary_bytes=sum(f['bytes'] for f in files.values() if f['encoding']=='base64'))))
