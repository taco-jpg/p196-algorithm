from pathlib import Path
import base64,gzip,hashlib,json,re
P=Path(__file__).resolve().parent;D=P/'generated01';OUT=P/'packet01';OUT.mkdir(exist_ok=False)
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,b):
 q=OUT/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
manifest=json.loads((D/'MANIFEST.json').read_bytes());raw=(P.parent/'execution01/RESULT_DATA.json').read_bytes();result=json.loads(raw)
assert pin(raw)==manifest['result'];checks=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
bindings=json.loads((D/'CASE_BINDINGS.json').read_bytes())
ck('189_exact_case_records',len(bindings['cases'])==189)
ck('single_input_pin',bindings['input']==pin(raw))
for i,(b,r) in enumerate(zip(bindings['cases'],result['results'],strict=True)):
 k=r['first_empty_phase']-22
 ck(f'case{i}:identity',b['case']==i and all(b[n]==r[n] for n in ['preimage','future','parameter','incoming_context','incoming_context_index','ports']))
 ck(f'case{i}:all_fixed_prefixes_bits',b['old_path_prefix_and_bits']==r['old_path'][:k+1])
 ck(f'case{i}:all_domains',b['domains']==r['frontiers'][:k+1])
 ck(f'case{i}:first_empty_exact',b['first_empty_phase']==r['first_empty_phase'] and b['frame_count']==k+1 and b['domains'][-1]==[] and all(b['domains'][:-1]))
 ck(f'case{i}:initial_domain',b['initial_domain']==r['frontiers'][0])
for f in manifest['sources']:
 b=(D/f['path']).read_bytes();ck(f['path']+':pin',pin(b)=={k:f[k] for k in ['git_blob','bytes','sha256']});save(f['path'],b)
for n in ['MANIFEST.json','COMPLETE_DECLARATIONS.json']:save(n,(D/n).read_bytes())
data=(D/'CASE_BINDINGS.json').read_bytes();packed=gzip.compress(data,9,mtime=0);encoded=base64.b64encode(packed).decode();parts=[]
for n,i in enumerate(range(0,len(encoded),48000)):
 name=f'case-bindings/parts/{n:03d}.b64';b=(encoded[i:i+48000]+'\n').encode();save(name,b);parts.append({'path':name,**pin(b)})
ck('case_bindings_roundtrip',gzip.decompress(base64.b64decode(''.join((OUT/p['path']).read_text().strip() for p in parts)))==data)
save('case-bindings/TRANSPORT.json',(json.dumps({'raw':pin(data),'raw_git_blob_role':'LOGICAL_HASH_ONLY','encoding':'concatenate stripped numbered parts, base64 decode, gzip decompress','packed':pin(packed),'parts':parts},indent=2)+'\n').encode())
ref=Path('/workspace/scratch/494839441414/semantic_third79_certificate_preparation/forest_consumer/called_sources/P196/W20ScalarT240/ActualPrefixForward.lean.txt').read_bytes();s=ref.decode();start=s.index('theorem partial_edge_forward');end=s.index('/-- A reusable actual-row bridge.',start)
api={'module':'P196.W20ScalarT240.ActualPrefixForward','source':pin(ref),'called_theorem':'W20ScalarT240.ActualPrefixForward.partial_edge_forward','full_declaration':s[start:end],'native_dependency_qualification':'Exact accepted object/dependency custody requested from runtime owner; source reused without reproof.','standard_apis':['List.all_eq_true','List.getD_eq_getElem?_getD','Bool.and_eq_true','decide_eq_true_eq']}
save('CALLED_API.json',(json.dumps(api,indent=2)+'\n').encode());save('reference/ActualPrefixForward.lean.txt',ref)
save('AUTHOR_COMPARISON.json',(json.dumps({'checks':checks,'checks_passed':len(checks),'query_replays':0,'transition_predicate_evaluations':0,'Lean_invocations':0},indent=2)+'\n').encode())
save('ARGUMENT.md',b'# Saved189 fixed-path lift certificates\n\nEach Frame records one exact old prefix, its phase, old inward bit and a finite coefficient domain. stepB checks forward closure of that domain under both next inward bits compatible with the recorded old bit. The existing partial_edge_forward theorem identifies the physical target with the computed raw output. Thus any shared physical lift propagates membership along the saved domains. Every serialized trace ends at its first empty domain, so no final seam hypothesis is needed.\n\nThe189 paths, source occurrences and initial domains are the precise ones in the completed chosen-path computation. Twenty-one groups contain nine paths each, followed by an aggregate membership theorem. This is not a complete cover of alternative paths or incoming occurrences, and no original root or cap is excluded. The serializer copies saved data; it does not recompute any transition. The explicit Lean finite checks and all proofs still require successful native compilation.\n')
for n in ['serialize_saved_trace.py','prepare_packet.py']:save(n,(P/n).read_bytes())
files=[{'path':str(q.relative_to(OUT)),**pin(q.read_bytes())} for q in sorted(OUT.rglob('*')) if q.is_file()]
save('INDEX.json',(json.dumps({'schema':'p196-saved189-finite-source-index-v1','status':'SOURCE_ONLY_NOT_INVOKED','files':files},indent=2)+'\n').encode())
allfiles=[q for q in sorted(OUT.rglob('*')) if q.is_file()];batch={};batches=[]
for q in allfiles:
 b=q.read_bytes();name=str(q.relative_to(OUT));item={'text':b.decode(),'pin':pin(b)}
 if batch and len(json.dumps({**batch,name:item}))>420000:batches.append(batch);batch={}
 batch[name]=item
if batch:batches.append(batch)
for i,batch in enumerate(batches):(P/f'CARRIER{i:02d}.json').write_text(json.dumps(batch))
print(json.dumps({'files':len(files)+1,'batches':len(batches),'static_checks':len(checks),'index':pin((OUT/'INDEX.json').read_bytes()),'kernel':manifest['sources'][0]}))
