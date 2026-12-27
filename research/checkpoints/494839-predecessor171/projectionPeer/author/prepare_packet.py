import hashlib,json,re,shutil
from pathlib import Path
B=Path(__file__).resolve().parent;R=B.parents[1]
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,v):
 b=(json.dumps(v,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode();(B/n).write_bytes(b);return pin(b)
refs={'PrefixPhysical':'semantic_terminal79_preparation/reference/PrefixPhysical.lean.txt','ExceptionalPrefix':'semantic_terminal79_preparation/reference/ExceptionalPrefix.lean.txt','Tail':'semantic_incoming_port_alternatives/reference/Tail.lean.txt','Spec':'semantic_terminal79_preparation/reference/Spec.lean.txt'}
for n,p in refs.items():shutil.copyfile(R/p,B/'reference'/f'{n}.lean.txt')
ref_files=sorted((B/'reference').glob('*.lean.txt'))
foundations=json.loads((R/'root_native4_repair_control_review/reference/MANIFEST.json').read_text())['foundation_bundle']['selected']
foundations={x['module'].split('.')[-1]:x for x in foundations}
for p in ref_files:assert pin(p.read_bytes())['sha256']==foundations[p.name.split('.')[0]]['source_sha256']
src=(B/'PartialPrefixProjection.lean.txt').read_text()
names=re.findall(r'(?m)^theorem (\w+)',src)
prints=re.findall(r'(?m)^#print axioms (\w+)$',src)
assert prints==names==['partialRaw_append_take','partial_edge_append_prefix','partial_edge_one_column']
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',re.sub(r'(?m)^#print axioms .*$', '',src))
api={'schema':'p196-partial-prefix-projection-full-api-v1','status':'SOURCE_ONLY_NOT_INVOKED','source':pin(src.encode()),'complete_source':src,'declarations':names,'complete_types':re.findall(r'(?ms)^theorem .*?(?= := by)',src),'prints':prints,'references':[{'path':'reference/'+p.name,'source':pin(p.read_bytes()),'qualification':foundations[p.name.split('.')[0]],'complete_text':p.read_text()} for p in ref_files],'called_project_apis':['norm_append_eq','norm_carry_le_one','norm_length_eq','W20ScalarGauge.list_eq_of_getD','partialRaw','partialEdgeB','norm','clock','advance','cut','leftLow','leftHigh','leftHighDigit','leftRow'],'proof_replays':0}
assert len(api['complete_types'])==3
ap=save('COMPLETE_API.json',api)
save('ARGUMENT.json',{'status':'SOURCE_ONLY_NOT_INVOKED','source':pin(src.encode()),'full_api':ap,'mathematics':['Low normalization preserves all indices below A.length.','Reversed normalization splits into reverse B then reverse A, with induced carry (norm B.reverse c).2.','Both clock formulas use preserved indices.','Coefficient bounds and high exit descend; bounded B and binary c imply binary induced carry.','Moving edges preserve the same consumed head; drop_take gives the projected destination.','For suffix [x], the induced carry is exactly (x+c)/10.'],'scope':'Any accepted partial edge. No finite exhaustion, cap existence, or P196 verdict.','native_invocations':0})
files=[B/'PartialPrefixProjection.lean.txt',B/'COMPLETE_API.json',B/'ARGUMENT.json',B/'prepare_packet.py',*ref_files]
ip=save('INDEX.json',{'schema':'p196-partial-prefix-projection-author-index-v1','status':'SOURCE_ONLY_NOT_INVOKED','files':[{'path':p.relative_to(B).as_posix(),**pin(p.read_bytes())} for p in files]})
hp=save('HANDOFF.json',{'schema':'p196-partial-prefix-projection-handoff-v1','status':'SOURCE_ONLY_NOT_INVOKED','source':pin(src.encode()),'index':ip,'full_api':ap,'declarations':3,'prints':3,'called_project_apis':14,'reference_source_hashes_match_exact_accepted191':5,'purpose':'Arbitrary partial-edge projection required for complete terminal65 fifth-column lift.','independent_peer':'PENDING','native':'NOT_INVOKED'})
print(json.dumps({'index':ip,'handoff':hp,'full_api':ap,'files':len(files)}))
