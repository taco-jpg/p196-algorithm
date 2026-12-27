from pathlib import Path
import json,hashlib,re,shutil
B=Path(__file__).resolve().parent;R=B.parents[1]
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,v):
 b=(json.dumps(v,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode();(B/n).write_bytes(b);return pin(b)
shutil.copyfile(B.parent/'Terminal65FifthLiftSpec.lean.txt',B/'Terminal65FifthLiftSpec.lean.txt')
sources=sorted(B.glob('*.lean.txt'));assert len(sources)==6
files=[];decls=[];prints=[]
for p in sources:
 s=p.read_text();assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',s)
 ns=re.findall(r'(?m)^(?:theorem|def|structure) (\w+)',s);ps=re.findall(r'(?m)^#print axioms (\w+)$',s)
 decls.extend(ns);prints.extend(ps);files.append({'path':p.name,'source':pin(p.read_bytes()),'complete_source':s,'declared_names':ns,'printed_names':ps})
assert len(prints)==8
api=save('COMPLETE_API.json',{'schema':'p196-terminal-five-positive-witness-full-api-v1','status':'SOURCE_ONLY_NOT_INVOKED','sources':files,'standard_apis':'List.all_eq_true, List.mem_range, List.mem_map, List.all_append, Nat.sub_self; exact Lean4.19 distribution.','calls':['Terminal65FifthLift.HasContinuation','Terminal65FifthLift.terminalB','ExceptionalPrefix.partialEdgeB','headDomain'],'new_declarations':len(decls),'prints':prints,'model_replays':0})
save('ARGUMENT.json',{'schema':'p196-terminal-five-positive-witness-argument-v1','status':'SOURCE_ONLY_NOT_INVOKED','exact_original_result':'075fb3f5e81801a1af88cf861b8c3332ca43c11c','selection':'One existing complete witness per old root; first stored positive witness for each of45 root indices. No search or predicate evaluation by serialization.','formal_claim':'For each q in the exact45 retainedRoots, there exists x<=18 with HasContinuation(q++[x]). This asserts a shared necessary-model path, not a physical cap.','proof':'Finite checks verify all675 shared row heads,630 original partial edges and45 exact terminal pairs. witness_sound converts each finite check to the frozen existential continuation definition. Exact list equality covers all45 roots.','negative_517_status':'COMPUTATIONAL_ONLY_NOT_FORMALIZED','positive_338_count_status':'COMPUTATIONAL_ONLY_NOT_FULLY_FORMALIZED','native_invocations':0})
allfiles=sorted(p for p in B.rglob('*') if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json'])
idx=save('INDEX.json',{'schema':'p196-terminal-five-positive-witness-author-index-v1','files':[{'path':p.relative_to(B).as_posix(),**pin(p.read_bytes())} for p in allfiles]})
hand=save('HANDOFF.json',{'status':'SOURCE_ONLY_NOT_INVOKED','index':idx,'full_api':api,'source_modules':6,'new_source_modules':5,'reused_uninvoked_spec':'2356c7b87324642abdb33c82e8820fbd3f7417d2','representatives':45,'shared_rows':675,'shared_edges':630,'printed_endpoints':8,'native':'NOT_INVOKED','independent_peer':'PENDING','source_pins':[{'name':p.name,**pin(p.read_bytes())} for p in sources]})
print(json.dumps({'index':idx,'handoff':hand,'full_api':api,'files':len(allfiles)}))
