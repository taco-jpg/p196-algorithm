from pathlib import Path
import base64,gzip,hashlib,json
WORK=Path('/workspace/scratch/494839441414/runtime_n12_x9_origin')
OUT=Path('/dev/shm/p196_runtime_n12_x9_origin_capture_494839')
OUT.mkdir(parents=True,exist_ok=True)
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
plan=json.loads((WORK/'SOURCE_PLAN.json').read_bytes());index=[]
for source in plan['sources']:
 name=source['module'].split('.')[-1]
 receipts=sorted((WORK/'execution'/name).glob('attempt*/EXECUTION.json'))
 successful=[p for p in receipts if json.loads(p.read_bytes())['status']==0]
 if not successful:continue
 assert len(successful)==1
 receipt=successful[0];r=json.loads(receipt.read_bytes())
 assert r['source']['git_blob']==source['git_blob'] and r['source_unchanged_during_run']
 dest=OUT/(name+'.ORIGINAL_OBJECT.json')
 if dest.exists():
  value=json.loads(dest.read_bytes());assert value['original_object']==r['original_object']
  index.append({'module':source['module'],'path':str(dest),'pin':pin(dest.read_bytes()),'original_object':r['original_object'],'execution':pin(receipt.read_bytes())})
  continue
 obj=(WORK/'lib/lean/P196/W20ScalarT240'/(name+'.olean')).read_bytes()
 assert pin(obj)==r['original_object']
 compressed=gzip.compress(obj,mtime=0);assert gzip.decompress(compressed)==obj
 value={'schema':'p196-qualified-original-object-lossless-v1','module':source['module'],'source':r['source'],'execution':pin(receipt.read_bytes()),'original_object':pin(obj),'encoding':'gzip+base64','compressed_sha256':hashlib.sha256(compressed).hexdigest(),'compressed_bytes':len(compressed),'data':base64.b64encode(compressed).decode(),'lossless_roundtrip_checked':True,'qualified_diagnostic_only':True,'canonical_acceptance':False,'object_rebuilt_for_publication':False}
 raw=(json.dumps(value,ensure_ascii=True,sort_keys=True,indent=2)+'\n').encode();dest.write_bytes(raw)
 index.append({'module':source['module'],'path':str(dest),'pin':pin(raw),'original_object':pin(obj),'execution':pin(receipt.read_bytes())})
(OUT/'INDEX.json').write_text(json.dumps(index,indent=2)+'\n')
print(json.dumps({'captured':len(index),'envelope_bytes':sum(r['pin']['bytes'] for r in index),'raw_original_bytes':sum(r['original_object']['bytes'] for r in index),'records':index}))
