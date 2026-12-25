from pathlib import Path
import json,hashlib,re,difflib
ROOT=Path('/workspace/scratch/ab208c869d0b/research_cache')
P=ROOT/'q1127161714_r2'
O=ROOT/'original_q1127161714_r1_3c1ab'
oldp=O/'actual-files/P196/Direct196Nongrowth/Q1127161714FourStepObstruction.lean'
newp=P/'Q1127161714FourStepObstruction.r2.lean.txt'
old=oldp.read_text();new=newp.read_text();prov=json.loads((P/'PROVENANCE_R2.json').read_text())
metaraw=(P/'ENDPOINTS.json').read_bytes();meta=json.loads(metaraw)
audit=(P/'ImportedAudit.lean.txt').read_text()
E=O/'modules/00-Q1127161714FourStepObstruction/evidence'
receipt=json.loads((E/'compile.json').read_text());log=(E/'compile.log').read_text()
checks=[]
def pin(p):
 p=Path(p);b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(n,c,e):
 assert c,n
 checks.append({'check':n,'pass':True,'evidence':e})
def same_pin(a,b):return all(a[k]==b[k] for k in ['bytes','sha256','git_blob'])
check('actual failed source pin',same_pin(pin(oldp),prov['previous_source']) and pin(oldp)['sha256']==receipt['source_sha256'],'Actual source from originalf632/run51813793482, not a planned-source reconstruction.')
check('repaired source pin',same_pin(pin(newp),prov['new_source']) and pin(newp)['bytes']==15141 and pin(newp)['sha256']=='b1c6e579780d6feb45f58a80f130d5df0f65a323de244510c5d31ef57ab1106d',pin(newp))
check('R1 source identity preserved',old==(ROOT/'q1127161714_r1/Q1127161714FourStepObstruction.r1.lean.txt').read_text(),'Both prior R1 repairs remain in the actual failed source.')
replacements=prov['exact_replacements']
check('exact two declared sites',len(replacements)==2 and [x['site'] for x in replacements]==['te0','re0'] and [x['observed_in_current_failure'] for x in replacements]==[True,False],'The observed te0 failure and preventive same-shape re0 normalization are distinguished explicitly.')
rebuilt=old
for r in replacements:
 check('unique forward site '+r['site'],rebuilt.count(r['old'])==r['count']==1 and r['new']=='  simp only [Nat.sub_zero] at '+r['site']+'\n'+r['old'],'One added simplification immediately before the existing rewrite; no rewrite is replaced.')
 rebuilt=rebuilt.replace(r['old'],r['new'])
check('exact forward reconstruction',rebuilt==new,'Every other source byte is unchanged.')
reverse=new
for r in reversed(replacements):
 check('unique reversal site '+r['site'],reverse.count(r['new'])==1,'One unique inserted line can be removed.')
 reverse=reverse.replace(r['new'],r['old'])
check('exact reversal to actual failed source',reverse==old,'No additional statement, arithmetic, helper, import or option edit.')
delta=list(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='genuine-r1-failed-source',tofile='proposed-r2-zero-subtraction-normalization'))
check('exact diff file',''.join(delta)==(P/'SOURCE_DIFF.patch').read_text(),'Only two added lines, zero deleted source lines.')
names=['growth_two_nongrowths_force_late_large','numeric_fourth_not_palindrome']
def header(s,n):return s.split('theorem '+n+'\n',1)[1].split(' := by\n',1)[0]
for name,example in zip(names,meta['type_examples']):
 check('unchanged complete type '+name,header(old,name)==header(new,name)==example.split('example\n',1)[1].split(' :=\n',1)[0],'Public type remains identical to the full imported audit example.')
check('entire numeric consumer unchanged',old.split('theorem numeric_fourth_not_palindrome',1)[1]==new.split('theorem numeric_fourth_not_palindrome',1)[1],'All Canonical/iterPairs/palindrome transport proof bytes remain exact.')
check('exact full2 endpoint metadata',metaraw==(ROOT/'q1127161714_r1/ENDPOINTS.json').read_bytes() and same_pin(pin(P/'ENDPOINTS.json'),prov['unchanged_endpoint_metadata']),'No public endpoint or audit-layout change.')
check('unchanged original full2 audit',audit==(O/'modules/00-Q1127161714FourStepObstruction/ImportedAudit.lean').read_text()==(ROOT/'q1127161714_r1/ImportedAudit.lean.txt').read_text() and same_pin(pin(P/'ImportedAudit.lean.txt'),prov['unchanged_full2_audit']),'Exact1584/b3a9 audit preserved from the failed original.')
check('audit regenerates exactly',meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+''.join('#print axioms '+e+'\n' for e in meta['endpoints'])==audit,'Both full public types and both axiom queries match.')
check('observed compiler failure exact',receipt['exit_code']==1 and receipt['status']=='FAIL' and log.count(': error:')==1 and ':190:10: error:' in log and 'carry s (M - 0)' in log and '  carry s M\n' in log,'The only reported diagnostic is the te0 rewrite shape mismatch.')
check('log hash matches actual receipt',hashlib.sha256(log.encode()).hexdigest()==receipt['log_sha256']=='510c040bfdfea36061bbc7163b99676f15c963b3caecd30f60891f24ed28adc9','The retained original log includes rejected sorryAx; no acceptance is inferred.')
check('preventive re0 has same exact shape','change r 0 + 10*(carry t 1 + carry t (M-0)) = 2*t 0 + carry t 0 + carry t (M-1) at re0\n  rw [tl1,ht0,tl0,tv0,tb1] at re0' in old,'The old expression contains carry t(M-0), while ht0 has carry t M=0. No original re0 error is claimed.')
foundation=(ROOT/'r5_review_dependencies/LychrelDigitSums.lean.txt').read_text()
check('existing Nat.sub_zero API evidence','simp only [columnSum, reflected, Nat.sub_zero]' in foundation,'The exact accepted Foundation source already uses this lemma under the pinned import closure.')
check('no dependency or option changes',re.findall(r'^(?:import|open|set_option).+$',old,re.M)==re.findall(r'^(?:import|open|set_option).+$',new,re.M),'Sole Foundation import and existing resource/elaboration settings remain exact.')
for relative,p in prov['failure_files'].items():
 check('retained actual failure pin '+relative,same_pin(pin(O/relative),p),'Cached original raw bytes match the declared five-file failure binding; no remote reintake.')
clean=re.sub(r'/\-.*?\-/','',new,flags=re.S)
check('no new placeholder or native command',not re.search(r'\b(sorry|admit|native_decide|unsafe)\b',clean),'Only source normalization was reviewed; no Lean/checker process or inverse/orbit evaluation.')
result={'schema':'p196-static-proof-repair-review-v1','status':'PASS_STATIC_EXACT_TWO_ZERO_SUBTRACTION_NORMALIZATIONS_FULL2_NO_NATIVE','reviewer':'support_witness_lean','source_author':'root','source_owner':None,'publication_status':'LOCAL_FROZEN_PENDING_ROOT_PUBLICATION','source':pin(newp),'actual_failed_source':pin(oldp),'audit':pin(P/'ImportedAudit.lean.txt'),'metadata':pin(P/'ENDPOINTS.json'),'provenance':pin(P/'PROVENANCE_R2.json'),'diff':pin(P/'SOURCE_DIFF.patch'),'checks':checks,'check_count':len(checks),'semantic_findings':[{'site':'te0','observed_failure':True,'effect':'Nat.sub_zero turns carry s(M-0) into carry s M before the unchanged hs0 rewrite.'},{'site':'re0','observed_failure':False,'effect':'The identical explicit carry t(M-0) form is normalized before the unchanged ht0 rewrite; this is preventive, not an observed native error.'}],'original_failure':prov['actual_failure'],'original_compile_receipt':pin(E/'compile.json'),'original_compile_log':pin(E/'compile.log'),'failure_ledger':prov['failure_ledger'],'original_attempt_status':'FAILED_NATIVE1_ACCEPTED0; no object/replay/audit acceptance','target_status':'R2_UNCOMPILED','native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'ref_mutations':0,'source_edits_requested':[]}
out=P/'support_source_repair_review.json';out.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':result['status'],'checks':len(checks),'review':pin(out)}))
