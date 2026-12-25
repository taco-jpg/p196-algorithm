from pathlib import Path
import json,re,hashlib,difflib
P=Path('/workspace/scratch/ab208c869d0b/research_cache/future_eleventh_exits');O=P/'revisions/r1';O.mkdir(parents=True,exist_ok=True)
s=(P/'ElevenSixFourteenFutureEleventhExits.lean.txt').read_text();a=(P/'ImportedAudit.lean.txt').read_text();m=json.loads((P/'ENDPOINTS.json').read_text())
old=s.split('theorem actual196_future_eleventh_exits\n',1)[1].split(' := by\n',1)[0];params,ret=old.split(' :\n',1)
marker='    let Q := nextColumns R L\n';lets=ret.split(marker,1)[0]+marker
head=params+' :\n'+lets+'    Q 5 = 16 ∨ Q 5 = 17 → 21 ≤ L ∧ (Q 5 = 17 → 23 ≤ L)'
name='actual196_future_eleventh_width';module=m['module'];proof=(P/'WIDTH_COROLLARY_PROOF.txt').read_text()
block='\ntheorem '+name+'\n'+head+' := by\n'+proof+'\n'
mark='\n#print axioms reflected_exit_width\n';assert s.count(mark)==1
source=s.replace(mark,block+mark,1).replace('end '+module,'#print axioms '+name+'\nend '+module)
ex='example\n'+head+' :=\n  '+module+'.'+name+' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
m['endpoints'].append(module+'.'+name);m['type_examples'].append(ex)
audit=m['audit_header']+'\n'.join(m['type_examples'])+'\n'+'\n'.join('#print axioms '+x for x in m['endpoints'])+'\n'
checks={'old_full2_source_exact_after_removal':source.replace(block,'',1).replace('#print axioms '+name+'\n','',1)==s,'old2_endpoints_retained':m['endpoints'][:2]==json.loads((P/'ENDPOINTS.json').read_text())['endpoints'],'old2_examples_retained':m['type_examples'][:2]==json.loads((P/'ENDPOINTS.json').read_text())['type_examples'],'same_actual_premises':head.split(' :\n',1)[0]==params,'full3':len(m['endpoints'])==len(m['type_examples'])==len(re.findall(r'(?m)^theorem ',source))==3,'full_audit_headers':re.findall(r'(?ms)^example\n(.*?) :=\n',audit)==[re.findall(r'(?ms)^theorem '+re.escape(e.split('.')[-1])+r'\n(.*?) := by\n',source)[0] for e in m['endpoints']],'no_holes_or_extra_execution':not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b',source),'only_existing_carry_collision':all(x in proof for x in ['carry u 8 = 1','carry u 9 = 1','carry u 10 = 1','carry u (L-10) = 0','carry u (L-11) = 0','carry T (L-11) = 1','carry T 11 = 0'])}
assert all(checks.values()),checks
pin=lambda t:{'bytes':len(t.encode()),'sha256':hashlib.sha256(t.encode()).hexdigest()}
pr={'status':'PRELAUNCH_FULL3_ADDITIVE_SOURCE_REVIEW_PENDING_NATIVE_PENDING','source':pin(source),'audit':pin(audit),'previous_full2_source':pin(s),'previous_full2_audit':pin(a),'scope':'Existing two full statements and proofs retained exactly. New actual width corollary has identical original premises. Qhigh forces L>=21; Q5=17 forces L>=23.','argument':'Earlier actual lowU8,9,10 all1 collide with backU10=0 at L18,19,20. Under Q17, eta0 collides with lowU10=1 at L21; theta1 collides with lowT11=0 at L22. Exact same canonical rows and cuts.','native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'author_checks':len(checks),'p196_status':'UNRESOLVED'}
outputs={'ElevenSixFourteenFutureEleventhExits.r1.lean.txt':source,'ImportedAudit.lean.txt':audit,'ENDPOINTS.json':json.dumps(m,indent=2,ensure_ascii=False)+'\n','PROVENANCE_R1.json':json.dumps(pr,indent=2)+'\n','STATIC_CHECKS.json':json.dumps(checks,indent=2)+'\n','SOURCE_APPEND.diff':''.join(difflib.unified_diff(s.splitlines(True),source.splitlines(True),fromfile='original-full2',tofile='additive-full3')),'original-full2.lean.txt':s,'original-full2-audit.lean.txt':a,'original-full2-ENDPOINTS.json':(P/'ENDPOINTS.json').read_text(),'WIDTH_COROLLARY_PROOF.txt':proof}
for name,text in outputs.items():
 (O/name).write_text(text)
 if name in ['ElevenSixFourteenFutureEleventhExits.r1.lean.txt','ImportedAudit.lean.txt','ENDPOINTS.json','PROVENANCE_R1.json']:print(json.dumps({'path':name,**pin(text)}))
