import json,pathlib,hashlib,re
prior=pathlib.Path('/home/agent/uniform_u14four_zero_0001/packet')
out=pathlib.Path('/home/agent/uniform_zero_unused_bound_0001/packet')
root='research/checkpoints/f86-fourteen-four-fifteenth-zero-unused-bound-repair-source-20261225'
parent='4575ebb2151c4df35035b27504e9db80f3ce3be7'
priorroot='research/checkpoints/f86-fourteen-four-fifteenth-zero-exclusion-source-20261225'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def put(n,d):
 p=out/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
contract=json.loads((prior/'SOURCE_CONTRACT.json').read_text());src=contract['source']['file'];audit=contract['audit']['file']
old=(prior/src).read_text();oldspan='private theorem nine_zero_cut (b : Nat) (hb : b ≤ 1)';newspan='private theorem nine_zero_cut (b : Nat) (_hb : b ≤ 1)'
assert old.count(oldspan)==1 and fp(old)['sha256']==contract['source']['sha256']
new=old.replace(oldspan,newspan);assert new.replace(newspan,oldspan)==old
(out/src).write_text(new);(out/audit).write_bytes((prior/audit).read_bytes())
put('SOURCE_DELTA.json',dict(schema=1,kind='ONE_PRIVATE_PARAMETER_LABEL',parent=parent,old_source=fp(old),new_source=fp(new),old=oldspan,new=newspan,occurrences=1,inverse='Replace the unique new header prefix by the old prefix; every other byte is identical.',observed_native_failure=False,reason='Independent static review identified an unused redundant Nat bound in nine_zero_cut. Only hb is renamed _hb; hypothesis, callers, theorem result, audit and mathematical proof remain identical.'))
contract['source']={'file':src,**fp(new)};put('SOURCE_CONTRACT.json',contract)
types=json.loads((prior/'PUBLIC_TYPES.json').read_text());put('PUBLIC_TYPES.json',types)
closure=json.loads((prior/'EXACT_SOURCE_CLOSURE.json').read_text())
put('INHERITED_SOURCE_CLOSURE.json',closure)
priorrows=[]
for p in sorted(prior.rglob('*')):
 if p.is_file():priorrows.append(dict(file=str(p.relative_to(prior)),**fp(p.read_bytes())))
put('PRIOR_PACKET_BINDINGS.json',dict(schema=1,commit=parent,tree='875100f163f0dc78549c2960e348a959270f8aae',root=priorroot,packet_tree='2bdad5ae398f34653b3b7aacdf42f586d6fa43bb',rows=priorrows,qualification='All 83 historical packet files remain inherited at their original immutable root; no historical byte is overwritten.'))
put('CURRENT_RESOLUTION.json',dict(schema=1,status='SOURCE_ONLY_UNCOMPILED',candidate_parent=parent,module=contract['module'],endpoint=contract['endpoint'],source=contract['source'],audit=contract['audit'],original_binders=17,original_premises=14,conclusion_implications=5,exact_source_scope={'new_modules':1,'endpoints':1},inherited_graph={'file':'INHERITED_SOURCE_CLOSURE.json',**fp((out/'INHERITED_SOURCE_CLOSURE.json').read_bytes())},scope={'accepted_inputs_at_source_freeze':51,'pending_inputs_at_source_freeze':3,'target':1,'nodes':55,'project_edges':91,'standard_edges':5},prior_current_source_metadata='Original source-bound contracts are historical. SOURCE_CONTRACT.json in this child selects the one-byte corrected source. All imports/provider/closure records stay exact and require separate native admission before execution.',later_native_admission='No later Fourth/Pruning receipt is inferred from this source correction.',source_review=None,native_acceptance=None,operations={'lean':0,'model':0,'native':0,'original_endpoint':0,'ref':0}))
checks=[]
def check(n,b):checks.append(dict(id=n,pass_=bool(b)))
check('one_original_span',old.count(oldspan)==1);check('one_new_span',new.count(newspan)==1);check('full_inverse',new.replace(newspan,oldspan)==old);check('one_added_byte',len(new.encode())==len(old.encode())+1)
check('audit_unchanged',(out/audit).read_bytes()==(prior/audit).read_bytes())
check('public_types_unchanged',(out/'PUBLIC_TYPES.json').read_bytes()==(prior/'PUBLIC_TYPES.json').read_bytes())
for field in ['complete_source_type','complete_literal_audit_type']:check('contract.'+field,contract[field]==json.loads((prior/'SOURCE_CONTRACT.json').read_text())[field])
for p in ['INHERITED_SOURCE_CLOSURE.json']:check('closure.unchanged',(out/p).read_bytes()==(prior/'EXACT_SOURCE_CLOSURE.json').read_bytes())
oldheaders=re.findall(r'^(?:private )?(?:theorem|def) .*?(?=:=)',old,re.M|re.S);newheaders=re.findall(r'^(?:private )?(?:theorem|def) .*?(?=:=)',new,re.M|re.S)
check('header_count',len(oldheaders)==len(newheaders))
for i,(a,b) in enumerate(zip(oldheaders,newheaders)):check('header_label_inverse:'+str(i),b.replace(newspan,oldspan)==a)
check('all_checks_pass',all(x['pass_'] for x in checks))
put('AUTHOR_DATA_CHECKS.json',dict(schema=1,status='PASS_AUTHOR_DATA',check_count=len(checks),failed=[x for x in checks if not x['pass_']],checks=[{('pass' if k=='pass_' else k):v for k,v in x.items()} for x in checks],qualification='Pure static string and byte checks; no Lean compilation or linter execution.'))
(out/'AUTHOR_DATA_BUILDER.py').write_bytes(pathlib.Path(__file__).read_bytes())
rows=[dict(file=str(p.relative_to(out)),**fp(p.read_bytes())) for p in sorted(out.rglob('*')) if p.is_file() and p.name!='SOURCE_MANIFEST.json']
put('SOURCE_MANIFEST.json',dict(schema=1,root=root,parent=parent,rows=rows,self_excluded=True,current_files=len(rows)+1))
payload={str(p.relative_to(out)):p.read_text() for p in sorted(out.rglob('*')) if p.is_file()}
(out.parent/'PUBLICATION_CONTENTS.json').write_text(json.dumps(payload,ensure_ascii=False))
print(json.dumps(dict(files=len(payload),checks=len(checks),source=fp(new),audit=fp((out/audit).read_bytes())),ensure_ascii=False))
