import base64,gzip,hashlib,json,pathlib,shutil,sys
def fpb(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def fp(p):return fpb(pathlib.Path(p).read_bytes())
def put(p,x):p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
for raw in sys.argv[1:]:
 B=pathlib.Path(raw);r=json.loads((B/'LEAN_VERIFICATION.json').read_text());assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'
 interfaces=json.loads((B/'PUBLIC_INTERFACES.json').read_text());module=pathlib.Path(r['stages'][0]['command'][-1]).stem;P=B/'packet';assert not P.exists();P.mkdir()
 assert len(r['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in r['stages'])
 for p in sorted(B.rglob('*')):
  if not p.is_file() or P in p.parents or p.suffix=='.olean' or p.name=='PACKET_MANIFEST.json':continue
  dst=P/p.relative_to(B);dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,dst)
 obj=B/(module+'.olean');assert fp(obj)==r['object'];original=obj.read_bytes();packed=gzip.compress(original,mtime=0);parts=[]
 for i in range(0,len(packed),300000):
  n=f'object_segments/part-{i//300000:04d}.txt';p=P/n;p.parent.mkdir(exist_ok=True);chunk=packed[i:i+300000];p.write_text(base64.b64encode(chunk).decode()+'\n');parts.append({'path':n,'decoded':fpb(chunk),'text':fp(p)})
 assert gzip.decompress(b''.join(base64.b64decode((P/x['path']).read_text()) for x in parts))==original
 put(P/'OBJECT_ENCODING.json',{'schema':1,'codec':'gzip-mtime0-base64-segments','object':r['object'],'compressed':fpb(packed),'parts':parts})
 put(P/'COMPONENT_REPORT.json',{'schema':1,'status':'PASS_LOCAL_COMPILE_OFFICIAL_REPLAY_FULL_LITERAL_AUDIT','module':module,'source':r['source'],'audit':r['audit'],'object':r['object'],'interfaces':interfaces,'argument_counts':{k:len(v['argument_names']) for k,v in interfaces.items()},'full_original17_headers_preserved':True,'full_public_suffix_unchanged':True,'new_actual_caller_premises':0,'actual_stages':r['stages'],'dependency_count':r['dependency_count'],'axioms':r['axioms'],'history_preserved':str(B/'history') if (B/'history').exists() else None,'finite_exploration_scope':'Closed scalar proof only. Full module remains uncompiled; complete unchanged public suffix and literal audit are bound. No global closure.','source_commit':None,'Git_publication_pending':True,'independent_review_pending':True,'new_provider_requests':0,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'})
 manifest={str(p.relative_to(P)):fp(p) for p in sorted(P.rglob('*')) if p.is_file()};put(B/'PACKET_MANIFEST.json',manifest)
 print(json.dumps({'module':module,'packet':str(P),'files':len(manifest),'text_bytes':sum(x['bytes'] for x in manifest.values()),'object':r['object'],'source':r['source'],'audit':r['audit'],'stages_seconds':[s['seconds'] for s in r['stages']]}))
