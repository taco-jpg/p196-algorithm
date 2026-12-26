from pathlib import Path
import json,hashlib,re
B=Path('/home/agent/root_eight17_simp_repair_source/packet');D=Path('/home/agent/root_eight_explicit_carry_repairs/eight17');O=Path('/home/agent/root_eight17_explicit_carry_source/packet');O.mkdir(parents=True,exist_ok=True);C=[];ROOT='research/checkpoints/f86-eight17-explicit-carry-source-20261225'
def sp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def ck(n,v):
 C.append({'name':n,'passed':bool(v)})
 if not v:raise AssertionError(n)
def put(n,b):
 p=O/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b if isinstance(b,bytes) else b.encode());p.chmod(0o644)
def write(n,v):put(n,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
manifest=json.loads((B/'SOURCE_MANIFEST.json').read_text());bindings={}
for p in sorted(B.rglob('*')):
 if p.is_file():
  n=str(p.relative_to(B));bindings[n]=sp(p.read_bytes())
  if n!='SOURCE_MANIFEST.json':ck('prior body '+n,all(bindings[n][k]==manifest['files'][n][k] for k in ['bytes','sha256','git_blob_sha1']))
ck('all46 prior bodies',len(bindings)==46)
old=(B/'draft/OuterElevenTenEightFourNineSeventeen.lean.txt').read_bytes();src=(D/'Source.lean.txt').read_bytes();aud=(D/'ImportedAudit.lean.txt').read_bytes();d=json.loads((D/'PROOF_DELTA.json').read_text())
ck('exact30283 source',len(src)==30283 and sp(src)['sha256']=='c300ec07ffad83465fe320d03a35bb9432dea464323010478e777de3947cd6fb')
ck('complete proof forward inverse',old.decode().count(d['before'])==1 and old.decode().replace(d['before'],d['after'],1)==src.decode() and src.decode().count(d['after'])==1 and src.decode().replace(d['after'],d['before'],1)==old.decode())
h=lambda s:re.findall(r'(?m)^(?:private )?theorem\s+[\s\S]*? := by',s)
ck('same20 theorem headers',h(src.decode())==h(old.decode()) and len(h(src.decode()))==20)
ep=json.loads((B/'ENDPOINTS.json').read_text())['endpoints'][0];mark='theorem '+ep['endpoint'].rsplit('.',1)[1];literal=src.decode().split(mark,1)[1].split(' := by',1)[0];suffix=src.decode()[src.decode().index(mark):]
ck('same original17/14 and4514 public suffix',literal==aud.decode().split('\nexample',1)[1].split(' :=',1)[0]==ep['literal_type'] and ep['original_binders']==17 and ep['original_premises']==14 and suffix==old.decode()[old.decode().index(mark):] and len(suffix.encode())==4514)
ck('same1775 audit',aud==(B/'draft/ImportedAudit.lean.txt').read_bytes() and len(aud)==1775)
ck('same imports/options',re.findall(r'(?m)^(?:import|set_option) .+$',src.decode())==re.findall(r'(?m)^(?:import|set_option) .+$',old.decode()))
ck('no admitted proof',not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',src.decode()+aud.decode()))
for n in ['ACCEPTED_INPUTS42.json','ENDPOINTS.json','EXACT_SOURCE_CLOSURE.json']:put(n,(B/n).read_bytes())
cl=json.loads((O/'EXACT_SOURCE_CLOSURE.json').read_text());im=json.loads((O/'ACCEPTED_INPUTS42.json').read_text());ck('same42 accepted43nodes79project5Std',len(im['imports'])==42 and cl['total_nodes']==43 and cl['project_edges']==79 and cl['standard_edges']==5 and cl['pending_dependency_modules']==[])
put('draft/OuterElevenTenEightFourNineSeventeen.lean.txt',src);put('draft/ImportedAudit.lean.txt',aud);put('PROOF_DELTA.json',(D/'PROOF_DELTA.json').read_bytes());put('prior_source/OuterElevenTenEightFourNineSeventeen.lean.txt',old)
review=json.loads(Path('/home/agent/root_eight17_explicit_carry_review_input.json').read_text())['body'].encode();ck('genuine prior10815 review',len(review)==10815 and sp(review)['sha256']=='b28935d59138d826381b0cd38c1ad7af607c2524e4260a7cf9f37ebe4a62411b');put('prior_review/INDEPENDENT_SOURCE_REVIEW.json',review)
write('PRIOR_SOURCE_BINDINGS.json',{'schema':1,'commit':'a0e55c4d0d3a4702abfe59e67b542e9ccc3d1dfc','root':'research/checkpoints/f86-eight17-simp-repair-source-20261225','verified_complete_bodies':46,'files':bindings,'prior_history_remains_immutable':True})
write('PUBLIC_TYPES.json',{'schema':1,'endpoint':ep['endpoint'],'original_binders':17,'original_premises':14,'additional_premises':0,'literal_full_type':literal,'full_public_suffix':sp(suffix.encode()),'source':sp(src),'audit':sp(aud)})
write('AUTHORITY_BINDINGS.json',{'schema':1,'sole_parent':'15636ea579a6ebc97d65eb3c93e455f9346140e3','parent_tree':'0ed2849c1efc40d7463e78824156d78a878527ea','prior_source':'a0e55c4d0d3a4702abfe59e67b542e9ccc3d1dfc','prior_source_review':'68f516d8fad37c41f60541f28af0666409071bdd','bypassed_disabled_controls':'15636ea579a6ebc97d65eb3c93e455f9346140e3','bypassed_controls_native_attempts':0,'original17_failure':'1eea2c841791bf47d9e73b204d7e4572a4c036eb','related_actual18_run':51884678468,'related_actual18_head':'50ee43c49b01f792bf5ba383e0e1e799233c77e3','related_actual18_error_lines':[83,86],'related_actual18_log_sha256':'5c2402c2c3db5093f0016283742025d16fa29653ff46d5316265c3473c95fa8f','qualification':'No native failure is asserted for bypassed17. The related actual18 run exposes the same nested-carry obstacle.','current_source':sp(src),'current_audit':sp(aud),'source_author':'root64','independent_source_review':'PENDING'})
write('STATUS.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','P196_status':'UNDECIDED','source':{'file':'draft/OuterElevenTenEightFourNineSeventeen.lean.txt',**sp(src)},'audit':{'file':'draft/ImportedAudit.lean.txt',**sp(aud)},'scope':{'accepted_inputs':42,'new_modules':1,'endpoints':1,'pending_inputs':0},'native_acceptance':False})
put('README.md','# Eight17 explicit carry split\n\nOnly grand_ninth_from_nine changes. The existing bounds force the nested reflected quotient to be0 or1. Splitting and rewriting it removes the arithmetic obstacle observed in the related Eight18 run. The previous pending17 source was never activated. All public hypotheses, conclusions, proof suffix, audit, imports, options and42 accepted dependencies remain unchanged. This source is uncompiled. All46 prior source bodies are bound at their immutable commit without duplicating the complete historical packet.\n')
put('authoring/freeze_source.py',Path(__file__).read_bytes());put('authoring/repair_proofs.py',Path('/home/agent/root_repair_eight_explicit_carry.py').read_bytes());write('AUTHOR_CHECKS.json',{'schema':1,'all_pass':True,'check_count':len(C),'checks':C,'Lean_processes':0,'model_evaluations':0,'provider_acquisitions':0})
write('SOURCE_MANIFEST.json',{'schema':1,'root':ROOT,'files':{str(p.relative_to(O)):sp(p.read_bytes()) for p in sorted(O.rglob('*')) if p.is_file() and p.name!='SOURCE_MANIFEST.json'},'excludes':['SOURCE_MANIFEST.json']})
rows=[{'path':ROOT+'/'+str(p.relative_to(O)),'mode':'100644','type':'blob','content':p.read_text()} for p in sorted(O.rglob('*')) if p.is_file()];p=O.parent/'GIT_PAYLOAD.json';p.write_text(json.dumps(rows,ensure_ascii=False));print(json.dumps({'files':len(rows),'checks':len(C),'payload_chars':len(p.read_text()),'source':sp(src),'audit':sp(aud)}))
