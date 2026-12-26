from pathlib import Path
import hashlib,json,re
B=Path('/home/agent/root_second38_decidable_source/packet')
O=Path('/home/agent/root_second38_bounded_simp_source/packet')
ROOT='research/checkpoints/f86-five-nine-eighth-second-bounded-simp-source-20261225'
PARENT='39535a730ad15e62693a13fdf038e26cc47cedb1'
TREE='9a193d1d2387c206f20fb581be625cfba21e3ba5'
C=[]
def sp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def ck(n,v):
 C.append({'name':n,'passed':bool(v)})
 if not v:raise AssertionError(n)
def put(n,b):
 p=O/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b if isinstance(b,bytes) else b.encode());p.chmod(0o644)
def write(n,v):put(n,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
O.mkdir(parents=True,exist_ok=True)
sn='draft/OuterElevenFiveNineEighthSecondSupport.lean.txt';an='draft/FullTypeAudit.lean.txt'
old=(B/sn).read_bytes();aud=(B/an).read_bytes();m=json.loads((B/'SOURCE_MANIFEST.json').read_text());bs={}
for p in sorted(B.rglob('*')):
 if p.is_file():
  n=str(p.relative_to(B));bs[n]=sp(p.read_bytes())
  if n!='SOURCE_MANIFEST.json':ck('complete prior body '+n,bs[n]==m['files'][n])
ck('exact18 prior bodies',len(bs)==18)
ck('exact19306 prior source',len(old)==19306 and sp(old)['sha256']=='75d7d91d0dad6833d75779605470b8e30ebea11d4c531d9fba43983d93676c09')
before='  all_goals unfold SecondEighthPorts SecondEighthPairs\n  all_goals revert hpCases hCompatible5 hCompatible6\n  all_goals decide\n'
after='''  all_goals revert hpCases hCompatible5 hCompatible6
  all_goals simp only [SecondEighthPorts, SecondEighthPairs, Compatible, labelClass,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceEqDiff, Nat.le_refl,
    eq_self, ne_eq, true_and, and_true, false_and, and_false,
    true_or, or_true, false_or, or_false, false_implies, true_implies,
    implies_true, ite_true, ite_false, not_true_eq_false, not_false_eq_true]
'''
ck('single exact final proof block',old.decode().count(before)==1)
src=old.decode().replace(before,after,1).encode()
ck('complete one-block inverse',src.decode().count(after)==1 and src.decode().replace(after,before,1).encode()==old)
headers=lambda s:re.findall(r'(?m)^(?:private )?theorem\s+[\s\S]*? := by',s)
ck('same17 theorem headers',headers(src.decode())==headers(old.decode()) and len(headers(src.decode()))==17)
mark=b'theorem actual196_0001000_eleven_five_nine_eighth_second_support';suffix=src[src.index(mark):]
ck('complete3518 public suffix unchanged',suffix==old[old.index(mark):] and len(suffix)==3518)
ck('same definitions andother proof bytes',src.decode().replace(after,before,1)==old.decode())
ck('same imports andoptions',re.findall(r'(?m)^(?:import|set_option) .+$',src.decode())==re.findall(r'(?m)^(?:import|set_option) .+$',old.decode()))
ck('audit5431 exact',len(aud)==5431 and sp(aud)['sha256']=='8f82357f5d351179d7ba1426f0d887803ff5066eeecc4b97ce5ce1c4a2f1cad3')
ck('no admitted or native decision code',not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',src.decode()+aud.decode()))
put(sn,src);put(an,aud);put('prior_source/OuterElevenFiveNineEighthSecondSupport.lean.txt',old);put('prior_source/SOURCE_MANIFEST.json',(B/'SOURCE_MANIFEST.json').read_bytes())
for n in ['EXACT_SOURCE_CLOSURE.json','CALCULATION_CUSTODY.json']:put(n,(B/n).read_bytes())
im=json.loads((B/'INPUT_BINDINGS38.json').read_text());im['current_target']['source']={k:v for k,v in sp(src).items() if k!='mode'};write('INPUT_BINDINGS38.json',im)
pub=json.loads((B/'PUBLIC_TYPES.json').read_text());pub['source']={'file':sn,**{k:v for k,v in sp(src).items() if k!='mode'}};pub['independent_source_review']=None;write('PUBLIC_TYPES.json',pub)
ck('original19 binders16premises unchanged',pub['original_binders']==19 and pub['original_premises']==16 and pub['public_new_width_or_time_assumptions']==0)
write('PROOF_DELTA.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','before':before,'after':after,'prior_source':sp(old),'source':sp(src),'audit':sp(aud),'complete_inverse':True,'changed_private_proofs':['scalar_second_eighth'],'new_premises':0,'finite304_case_split_unchanged':True,'new_model_evaluations':0,'reason':'Normalize closed arithmetic and propositional leaves using an explicit core simp whitelist. Avoid synthesizing one Decidable tree for the entire expanded conclusion. No context-wide simp_all and no increased limits.'})
write('PRIOR_SOURCE_BINDINGS.json',{'schema':1,'commit':PARENT,'root':'research/checkpoints/f86-five-nine-eighth-second-decidable-source-20261225','verified_complete_bodies':18,'files':bs,'prior102_source_packet':'cc56600377331d0835a316a768c8e28e22d5cd75','prior_records_remain_immutable':True})
write('AUTHORITY_BINDINGS.json',{'schema':1,'sole_parent':PARENT,'parent_tree':TREE,'prior_native_attempts':0,'source_author':'root64','independent_source_review':'PENDING','review_findings':{'cc566':'Both result predicates need exposure for ordinary decidability.','39535':'The expanded whole-goal ordinary instance tree exceeds the recorded core instance-size128; source-only finding, no native failure.'},'normalization_scope':'Goal only after reverting three closed hypotheses; fixed numeral simprocs and explicit logical simplification lemmas.','limits_unchanged':True,'prior304_model_preserved':True})
write('PRIMARY_API_BINDINGS.json',{'schema':1,'verification':'Cap independently read the complete official Lean4.19 source files. Current root uses the exact verified declaration names; current independent source review remains pending.','official_nat_simprocs':{'path':'src/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean','reported_ref':'6caaee842','bytes':15869,'sha256':'3f5242bbc37015bd2b92e8ca6a1688b543950cb41c21e53d76d035ed637b8fe5'},'official_simp_lemmas':{'path':'src/Init/SimpLemmas.lean','reported_ref':'6caaee842','bytes':17555,'sha256':'03ae535461d92c3bc9837d3d54b49ce7f7e8237003fb45873ca3c2aae0835833'},'current_independent_source_review_must_check_all_used_names':True})
write('STATUS.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','P196_status':'UNDECIDED','source':{'file':sn,**sp(src)},'audit':{'file':an,**sp(aud)},'scope':{'accepted_inputs':38,'new_modules':1,'endpoints':1,'stages':3,'original_binders':19,'original_premises':16},'full_public_suffix':sp(suffix),'native_acceptance':False})
put('README.md','# Second FiveNine eighth support: bounded final simplification\n\nOnly the final proof block of scalar_second_eighth changes. The existing304 closed scalar cases,61 correlated alternatives, original19/16 public contract, complete audit, all other proofs and every resource option remain unchanged. An explicit core numeral and propositional simp whitelist avoids synthesizing a single large decidability instance for the expanded result. The previous source has never run natively. Current source is UNCOMPILED and requires genuine independent review and the complete original native gate.\n')
put('authoring/freeze_source.py',Path(__file__).read_bytes());write('AUTHOR_CHECKS.json',{'schema':1,'all_pass':True,'check_count':len(C),'checks':C,'Lean_processes':0,'model_evaluations':0,'provider_original_acquisitions':0})
write('SOURCE_MANIFEST.json',{'schema':1,'root':ROOT,'publication_parent':PARENT,'files':{str(p.relative_to(O)):sp(p.read_bytes()) for p in sorted(O.rglob('*')) if p.is_file() and str(p.relative_to(O))!='SOURCE_MANIFEST.json'},'excludes':['SOURCE_MANIFEST.json'],'current_source':sp(src),'current_audit':sp(aud),'native_acceptance':False})
rows=[{'path':ROOT+'/'+str(p.relative_to(O)),'mode':'100644','type':'blob','content':p.read_text()} for p in sorted(O.rglob('*')) if p.is_file()];pp=O.parent/'GIT_PAYLOAD.json';pp.write_text(json.dumps(rows,ensure_ascii=False));result={'files':len(rows),'checks':len(C),'payload_chars':len(pp.read_text()),'source':sp(src),'audit':sp(aud),'parent':PARENT,'parent_tree':TREE,'root':ROOT};(O.parent/'BUILD_RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
