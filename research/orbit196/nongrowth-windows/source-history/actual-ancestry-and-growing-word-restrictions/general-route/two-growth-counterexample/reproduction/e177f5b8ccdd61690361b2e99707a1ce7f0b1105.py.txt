from pathlib import Path
import base64,gzip,hashlib,json,re
BASE=Path(__file__).resolve().parent
def pin(b):
 return dict(blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def save(name,v):
 b=(json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode();(BASE/name).write_bytes(b);return pin(b)
gate=json.loads((BASE/'attempt001/result.json').read_text())
assert gate['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT'
target=BASE/'lib/P196/GenericTwoGrowthLowWordCounterexample.olean'
raw=target.read_bytes();assert pin(raw)==gate['object']
intent=BASE/'object-encode-start.json';assert not intent.exists()
with intent.open('x') as f: json.dump({'source':gate['source'],'object':gate['object'],'gate':pin((BASE/'attempt001/result.json').read_bytes()),'encoding_count':1},f,indent=2);f.write('\n')
packet=base64.b64encode(gzip.compress(raw,mtime=0))+b'\n'
(BASE/'object.gz.b64').write_bytes(packet)
transport=save('object-transport.json',{'schema':'p196.generic-counterexample.once-only-transport.v1','object':gate['object'],'source':gate['source'],'encoding':'gzip-base64-LF','physical':pin(packet),'encoding_count':1,'decoding_count':0,'parent_codecs':0})
closure=json.loads((BASE/'reports/import-closure.json').read_text())
inputs={}
for p in sorted((BASE/'attempt001').iterdir()):
 if p.is_file() and p.suffix!='.olean': inputs['attempt001/'+p.name]=p.read_text()
for name in ['run_gate.py','reports/import-closure.json','reports/current-endpoints.json','sources/P196/GenericTwoGrowthLowWordCounterexample.lean','object-encode-start.json','object-transport.json']:
 inputs[name]=(BASE/name).read_text()
parents=[]
for r in closure['rows']:
 b=Path(r['source_path']).read_bytes();assert pin(b)==r['source']
 parents.append({'module':r['module'],'source':r['source'],'object':r['object'],'imports':r['imports'],'complete_source':b.decode()})
source=inputs['sources/P196/GenericTwoGrowthLowWordCounterexample.lean']
marks=list(re.finditer(r'^(?:private )?(?:theorem|def)\s+(\w+)',source,re.M));decls=[]
for j,m in enumerate(marks):
 end=marks[j+1].start() if j+1<len(marks) else source.index('#print axioms')
 span=source[m.start():end]
 decls.append({'name':m.group(1),'start':m.start(),'end':end,'complete_span':span,'span_pin':pin(span.encode())})
api={'schema':'p196.generic-counterexample.complete-author-api.v1','status':'NATIVE3_CLOSED_CURRENT_PEER_PENDING','source':gate['source'],'object':gate['object'],'complete_source':source,'complete_declarations':decls,'complete_defining_documents':parents,'complete_native_gate':gate,'complete_input_pins':{k:pin(v.encode()) for k,v in inputs.items()},'classification':'REJECTED_UNQUALIFIED_RESEARCH_ROUTE','seed':9019,'decimal196_resolved':False,'actual196_occurrence_claimed':False,'new_actual196_exclusion_credit':0,'previous_native_proofs_repeated':0}
pinputs=save('complete-inputs.json',inputs);papi=save('complete-api.json',api)
physical=[]
for name in ['complete-inputs.json','complete-api.json','object.gz.b64','object-transport.json','object-encode-start.json','package.py','run_gate.py','reports/import-closure.json','reports/current-endpoints.json','sources/P196/GenericTwoGrowthLowWordCounterexample.lean']:
 b=(BASE/name).read_bytes();physical.append({'path':name,'pin':pin(b)})
for p in sorted((BASE/'attempt001').iterdir()):
 if p.is_file() and p.suffix!='.olean':physical.append({'path':p.relative_to(BASE).as_posix(),'pin':pin(p.read_bytes())})
index={'schema':'p196.generic-counterexample.physical-index.v1','status':'NATIVE3_CLOSED_CURRENT_PEER_PENDING','source':gate['source'],'raw_object_identity_only':gate['object'],'gate':pin((BASE/'attempt001/result.json').read_bytes()),'complete_inputs':pinputs,'complete_api':papi,'physical_artifacts':physical,'encoding_count':1,'parent_rebuilds':0,'current_source_peer':'PENDING','classification':'REJECTED_UNQUALIFIED_RESEARCH_ROUTE','actual196_resolved':False}
pi=save('index.json',index)
print(json.dumps({'index':pi,'api':papi,'inputs':pinputs,'transport':transport,'packet':pin(packet),'physical_files':len(physical),'declarations':len(decls)}))
