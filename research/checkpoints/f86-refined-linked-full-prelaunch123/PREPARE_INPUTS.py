from pathlib import Path
import hashlib,json,shutil,os,difflib
B=Path(__file__).resolve().parent;F=Path('/workspace/scratch/root64-refined-three-scalars-full121');G=Path('/workspace/scratch/root64-refined-linked-normalization122/packet')
def read(p):return json.loads(Path(p).read_text())
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,v):(B/n).write_text(json.dumps(v,indent=2)+'\n')
original=(F/'RUN_TARGET_LOCAL.py').read_text();s=original
old="G=pathlib.Path('/workspace/scratch/root64-refined-rows-scalar120/packet')"
new="G=pathlib.Path('/workspace/scratch/root64-refined-linked-normalization122/packet')"
assert s.count(old)==1;s=s.replace(old,new)
old="assert refined['candidate']=='f2ecf5f4ab32c9ea3988bad69bec11d33c1c1b85'";assert s.count(old)==1;s=s.replace(old,"assert refined['candidate']=='bc8b112b98e9ddcaf86d538a7d777928b25e6097'")
old="assert refined['genuine_peer_main']==fp(B/'peer/INDEPENDENT_SOURCE_REVIEW.json')"
new=old+"\nassert refined['future22_genuine_peer_main']==fp(B/'peer/FUTURE22_INDEPENDENT_SOURCE_REVIEW.json')\nlinked=read(B/'CHECKED_SCALAR_INPUTS.json')\nassert authority['checked_scalar_inputs']==fp(B/'CHECKED_SCALAR_INPUTS.json')\nassert linked['status']=='EXACT_ALREADY_CHECKED_OBJECTS_ONLY' and linked['object_count']==3\nassert len(linked['objects'])==3 and linked['new_native_supplier_processes']==0"
assert s.count(old)==1;s=s.replace(old,new)
old="if index==0:\n objects.mkdir(exist_ok=False)"
new="for relative,checked in linked['objects'].items():\n assert relative==checked['module']+'.olean' and relative not in accepted\n assert fp(checked['path'])==checked['binding']\n accepted[relative]=checked['binding']\nif index==0:\n objects.mkdir(exist_ok=False)"
assert s.count(old)==1;s=s.replace(old,new)
old="return {'original_accepted':63,'checked_new_predecessors':index+1,'standard_objects':1471,'runtime_components':5,'full5145_equivalence':False}"
new="return {'original_accepted':63,'checked_new_predecessors':index+1,'checked_scalar_dependencies':3,'total_input_objects':len(accepted),'standard_objects':1471,'runtime_components':5,'full5145_equivalence':False}"
assert s.count(old)==1;s=s.replace(old,new)
(B/'RUN_TARGET_LOCAL.py').write_text(s)
(B/'WRAPPER_EXACT_DIFF.patch').write_text(''.join(difflib.unified_diff(original.splitlines(True),s.splitlines(True),fromfile='closed121/RUN_TARGET_LOCAL.py',tofile='full123/RUN_TARGET_LOCAL.py')))
for n in ['EXACT_FIVE_TARGETS.json','FIVE_SOURCE_ADMISSION.json','FORWARD_REPAIR_ADMISSION.json']:shutil.copyfile(F/n,B/n)
shutil.copyfile(G/'CHECKED_SCALAR_INPUTS.json',B/'CHECKED_SCALAR_INPUTS.json')
(B/'target_00').mkdir(exist_ok=False);shutil.copyfile(F/'target_00/RUN.json',B/'target_00/RUN.json')
reused=read(F/'PREDECESSOR_REUSE.json');inputs=dict(reused['input_bindings']);assert len(inputs)==65
(B/'objects').mkdir(exist_ok=False)
for rel,pin in inputs.items():
 src=F/'objects'/rel;actual=fp(src);assert all(actual[k]==v for k,v in pin.items());dst=B/'objects'/rel;dst.parent.mkdir(parents=True,exist_ok=True);os.link(src,dst);assert fp(dst)==actual
linked=read(B/'CHECKED_SCALAR_INPUTS.json')
for rel,item in linked['objects'].items():
 assert rel not in inputs;src=Path(item['path']);assert fp(src)==item['binding'];dst=B/'objects'/rel;os.link(src,dst);assert fp(dst)==item['binding'];inputs[rel]=item['binding']
assert len(inputs)==68
put('PREDECESSOR_REUSE.json',{'schema':1,'status':'EXACT65_PREDECESSOR_PLUS3_CHECKED_SCALAR_OBJECTS_HARDLINKED','forward_source_run':str(F/'target_00/RUN.json'),'forward_report':fp(B/'target_00/RUN.json'),'forward_result':'c9978b95c85fb42bd60b8055401e88db7209d766','input_count':68,'input_bindings':inputs,'checked_scalar_input_manifest':fp(B/'CHECKED_SCALAR_INPUTS.json'),'new_native_processes':0,'original_predecessor_stage_reruns':0,'original_scalar_stage_reruns':0})
put('PREPARATION_STATUS.json',{'status':'SOURCE_WRAPPER_AND68_INPUTS_PREPARED_PEER_PENDING','candidate':'bc8b112b98e9ddcaf86d538a7d777928b25e6097','source':fp(G/'FULL_SOURCE_REPAIRED.lean.txt'),'native_processes':0,'authority_created':False,'P196':'UNDECIDED'})
print(json.dumps({'status':'SOURCE_WRAPPER_AND68_INPUTS_PREPARED_PEER_PENDING','wrapper':fp(B/'RUN_TARGET_LOCAL.py'),'inputs':68,'native_processes':0}))
