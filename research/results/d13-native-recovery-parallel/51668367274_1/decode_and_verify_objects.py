from pathlib import Path
import base64,gzip,hashlib,io,json,os
root=Path('/tmp/p196_d13_hosted_recovery_intake')
plan=json.loads((root/'DECODE_PLAN.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
result={'status':'EXACT_RAW_AND_PUBLISHED_OBJECT_BYTES_VERIFIED','source_commit':plan['source_commit'],'receipt_commit':plan['receipt_commit'],'files_checked':0,'materialization_newline_adjustments':[],'objects':{},'compiler_calls':0,'checker_calls':0}
out=root/'verified_new'
for lane,p in plan['lanes'].items():
 lane_root=root/lane
 for rel,pin in p['files'].items():
  path=lane_root/rel
  assert path.is_file() and not path.is_symlink(),rel
  b=path.read_bytes()
  if len(b)==pin['bytes']+1 and b.endswith(b'\n') and sha(b[:-1])==pin['sha256']:
   path.write_bytes(b[:-1]); b=b[:-1]; result['materialization_newline_adjustments'].append(lane+'/'+rel)
  assert len(b)==pin['bytes'] and sha(b)==pin['sha256'],(lane,rel,len(b),pin)
  result['files_checked']+=1
 manifest=p['manifest']
 assert manifest==json.loads((lane_root/'accepted-objects/manifest.json').read_text())
 assert (lane_root/'accepted-objects/manifest.sha256').read_text().split()[0]==sha((lane_root/'accepted-objects/manifest.json').read_bytes())
 master=json.loads((lane_root/'strict-object-verification.json').read_text())
 assert master['status']=='passed' and manifest['original_gate_status']=='passed'
 assert manifest['source_commit']==plan['source_commit'] and manifest['original_master_sha256']==p['master_sha256']
 assert master['completed_targets']==manifest['selected']
 assert not manifest['compiler_or_replay_invoked'] and not manifest['new_mathematical_credit']
 helper=json.loads((lane_root/'publication-helper-status.json').read_text())
 assert helper['exit_code']==0 and helper['helper_sha256']==manifest['publication_helper_sha256']=='bbc69e609a9b98519cda5af1b029ab442c354934fc5405326d55a2ffef72c7f2'
 assert sha((lane_root/'publication-helper.log').read_bytes())==helper['log_sha256']
 for module,r in manifest['published'].items():
  assert module.startswith('P196.') and all(x.isidentifier() for x in module.split('.'))
  target=master['targets'][module]
  assert target['status']=='passed' and target['strict_object_and_replayed_object_identical']
  assert target['source']==r['original_source_path'] and target['object']==r['original_object_path']
  assert target['source_sha256']==r['source_sha256'] and target['object_sha256']==r['object_sha256']
  assert target['axioms']==r['axioms'] and r['selector']==['targets',module]
  assert r==json.loads((lane_root/'accepted-objects/objects'/f'{module}.json').read_text())
  src=(lane_root/'accepted-objects'/r['source_file']).read_bytes()
  assert len(src)==r['source_bytes'] and sha(src)==r['source_sha256']
  enc=(lane_root/'accepted-objects'/r['encoded_object_file']).read_bytes()
  assert len(enc)==r['base64_bytes'] and sha(enc)==r['base64_sha256']
  compressed=base64.b64decode(b''.join(enc.split()),validate=True)
  assert base64.b64encode(compressed)==b''.join(enc.split())
  assert len(compressed)==r['gzip_bytes'] and sha(compressed)==r['gzip_sha256'] and compressed[4:8]==b'\x00'*4
  assert 0<r['object_bytes']<=33554432
  with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as f:
   obj=f.read(r['object_bytes']+1)
   assert len(obj)==r['object_bytes'] and f.read(1)==b''
  assert sha(obj)==r['object_sha256']==r['roundtrip_sha256'] and len(obj)==r['roundtrip_bytes']
  rel=Path(*module.split('.'))
  sp=out/'sources'/rel.with_suffix('.lean'); op=out/'lib'/rel.with_suffix('.olean')
  for path,data in ((sp,src),(op,obj)):
   path.parent.mkdir(parents=True,exist_ok=True)
   if path.exists(): assert path.read_bytes()==data
   else:
    tmp=path.with_name(path.name+'.tmp')
    with tmp.open('xb') as f: f.write(data);f.flush();os.fsync(f.fileno())
    os.replace(tmp,path)
   assert sha(path.read_bytes())==sha(data);path.chmod(0o444)
  result['objects'][module]={'lane':lane,'source':str(sp),'source_sha256':sha(src),'source_bytes':len(src),'object':str(op),'object_sha256':sha(obj),'object_bytes':len(obj),'compressed_sha256':sha(compressed),'encoded_sha256':sha(enc),'original_source_path':target['source'],'original_object_path':target['object'],'new_proof_execution':False}
body=(json.dumps(result,indent=2)+'\n').encode()
p=root/'OBJECT_BYTE_INTAKE.json'
with p.open('xb') as f:f.write(body);f.flush();os.fsync(f.fileno())
print(json.dumps({'receipt_sha256':sha(body),'receipt_bytes':len(body),'receipt_path':str(p),'result':result}))
