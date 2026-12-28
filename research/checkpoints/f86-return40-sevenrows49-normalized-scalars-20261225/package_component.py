from pathlib import Path
import json,hashlib,gzip,base64,shutil,sys
p=Path(sys.argv[1]);m=sys.argv[2];scope=json.loads(Path(sys.argv[3]).read_text());out=p/'packet';out.mkdir(exist_ok=True)
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,j):q=out/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(json.dumps(j,indent=2,ensure_ascii=True)+'\n')
r=json.loads((p/'LEAN_VERIFICATION.json').read_text());assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert fp((p/(m+'.lean')).read_bytes())==r['source'] and fp((p/(m+'Audit.lean')).read_bytes())==r['audit']
obj=(p/(m+'.olean')).read_bytes();assert fp(obj)==r['object']
assert len(r['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] and s['object']==r['object'] and s['dependency_objects_unchanged'] for s in r['stages'])
for s in r['stages']:assert hashlib.sha256((p/s['log']).read_bytes()).hexdigest()==s['log_sha256']
for path,pin in r['dependency_objects_before'].items():assert fp(Path(path).read_bytes())==pin
skip={'PACKET_MANIFEST.json','PUBLICATION_PAYLOAD.json','GIT_PUBLICATION_COMPLETE.json','SCOPE_INPUT.json'}
for f in p.iterdir():
 if f.is_file() and f.suffix in ['.lean','.json','.log','.py'] and f.name not in skip:shutil.copyfile(f,out/f.name)
if (p/'history').exists():shutil.copytree(p/'history',out/'history',dirs_exist_ok=True)
compressed=gzip.compress(obj,mtime=0);assert gzip.decompress(compressed)==obj
(out/(m+'.olean.gz')).write_bytes(compressed)
put('OBJECT_ENCODING.json',{'schema':1,'codec':'gzip-mtime0','file':m+'.olean.gz','compressed':fp(compressed),'object':fp(obj)})
scope.update({'module':m,'source':r['source'],'audit':r['audit'],'object':r['object'],'full_public_types':json.loads((p/'PUBLIC_TYPES.json').read_text()),'current_successful_stages':r['stages'],'current_successful_seconds':sum(s['seconds'] for s in r['stages']),'dependency_count':r['dependency_count'],'axioms':r['axioms'],'full_original196_consumer_unchanged':'6dcaf25d139d9a90f0d1f106c7b9ce2f33f6dbb9','full_original196_endpoint_compiled':False,'whole_branch_exclusion':False,'accepted_global_pool_change':0,'P196':'UNDECIDED'})
put('COMPONENT_SCOPE.json',scope)
(out/'README.md').write_text('# '+m+'\n\n'+scope['description']+'\n\nAll current source, literal audit, object carrier and saved stage outputs are included. This is a checked conditional component, not full original196 compilation or branch closure. No historical passed stage was rerun.\n')
manifest={str(f.relative_to(out)):fp(f.read_bytes()) for f in sorted(out.rglob('*')) if f.is_file()};(p/'PACKET_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
files={n:(out/n).read_text() for n in manifest if not n.endswith('.gz')};binary={n:base64.b64encode((out/n).read_bytes()).decode() for n in manifest if n.endswith('.gz')}
payload=json.dumps({'files':files,'binary':binary,'manifest':manifest},ensure_ascii=True,separators=(',',':'));(p/'PUBLICATION_PAYLOAD.json').write_text(payload)
print(json.dumps({'files':len(manifest),'payload_bytes':len(payload),'source':r['source'],'audit':r['audit'],'object':r['object']}))
