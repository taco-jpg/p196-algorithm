from pathlib import Path
import base64,gzip,hashlib,json
run=Path('/workspace/scratch/uniform-original17-shared-types-native-preparation-0001')
out=Path('/workspace/scratch/uniform-original17-shared-types-checked-0001/packet')
out.mkdir(parents=True,exist_ok=True)
report=json.loads((run/'LEAN_VERIFICATION.json').read_text())
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
rows=[]
for index,(module,expected) in enumerate(report['generated_objects'].items()):
 path=run/'objects'/(module.replace('.','/')+'.olean')
 raw=path.read_bytes();assert pin(raw)==expected
 packed=gzip.compress(raw,compresslevel=9,mtime=0);encoded=base64.b64encode(packed).decode()
 assert gzip.decompress(base64.b64decode(encoded,validate=True))==raw
 parts=[]
 for n,start in enumerate(range(0,len(encoded),98304)):
  body=encoded[start:start+98304];name='object_carriers/object'+str(index)+'/part'+str(n).zfill(3)+'.b64'
  target=out/name;target.parent.mkdir(parents=True,exist_ok=True);target.write_text(body)
  parts.append({'path':name,**pin(body.encode())})
 assert path.read_bytes()==raw
 rows.append({'module':module,'actual_path':str(path),'relative_module_path':module.replace('.','/')+'.olean',
  'raw':expected,'permissions':path.stat().st_mode&0o777,'gzip':pin(packed),'gzip_mtime':0,'encoding':'gzip+base64',
  'base64':pin(encoded.encode()),'parts':parts,'parts_join':'exact concatenation, no whitespace removal',
  'roundtrip_exact':True,'actual_object_after_encoding_unchanged':True})
(out/'OBJECT_ENCODING.json').write_text(json.dumps({'schema':1,'status':'EXACT_TWO_COMPLETED_OBJECTS_ENCODED','objects':rows,
 'source_native_report':pin((run/'LEAN_VERIFICATION.json').read_bytes()),'new_native_processes':0,
 'accepted_object_recompilation':0,'global_pool_admission':False},indent=2)+'\n')
inp=json.loads((run/'INPUT_BINDINGS.json').read_text());checks=[]
for role,row in inp['sources'].items():
 actual=pin(Path(row['path']).read_bytes());assert actual==row['binding'];checks.append({'role':role,'path':row['path'],'binding':actual,'exact':True})
checks.append({'role':'input_map','path':str(run/'INPUT_BINDINGS.json'),'binding':pin((run/'INPUT_BINDINGS.json').read_bytes()),'exact':True})
(out/'CURRENT_SOURCE_AND_INPUT_READBACK.json').write_text(json.dumps({'schema':1,'status':'PASS_CURRENT_COMPLETE_BYTE_IDENTITIES','rows':checks,'new_native_processes':0},indent=2)+'\n')
print(json.dumps({'objects':[{'module':x['module'],'raw_bytes':x['raw']['bytes'],'gzip_bytes':x['gzip']['bytes'],'parts':len(x['parts'])} for x in rows],'source_files':4,'native_processes_started':0}))
