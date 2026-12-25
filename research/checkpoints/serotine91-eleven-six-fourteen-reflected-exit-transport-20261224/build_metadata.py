from pathlib import Path
import hashlib, json, re
ROOT=Path('/workspace/scratch/ab208c869d0b/research_cache')
P=ROOT/'reflected_exit_transport'
NAME='ElevenSixFourteenReflectedExitTransport'
MOD='P196.Direct196Nongrowth.'+NAME
EP='physical_reflected_five_nine_transport'
src=P/(NAME+'.lean.txt')
S=src.read_text()
parent=ROOT/'future_eighth_cuts/ElevenSixFourteenFutureEighthCuts.lean.txt'
F=parent.read_text()
def pin(p):
 p=Path(p);b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'gitblob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
head=S.split('theorem '+EP+'\n',1)[1].split(' := by\n',1)[0]
example='example\n'+head+' :=\n  '+MOD+'.'+EP+' u L i hu hi hU0 hT0 hUL hUB hTL hTB hui\n'
audit_header='import '+MOD+'\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\nopen DecimalPrefixObstruction\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n'
meta={'module':MOD,'endpoints':[MOD+'.'+EP],'type_examples':[example],'audit_header':audit_header,'audit_layout':'batched'}
(P/'ENDPOINTS.json').write_text(json.dumps(meta,indent=2,ensure_ascii=False)+'\n')
(P/'ImportedAudit.lean.txt').write_text(audit_header+example+'\n#print axioms '+MOD+'.'+EP+'\n')
checks=[]
def ck(n,c):
 assert c,n
 checks.append({'check':n,'pass':True})
ck('sole direct FutureEighth import',re.findall(r'^import (.+)$',S,re.M)==['P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts'])
ck('one public endpoint',re.findall(r'^theorem (\w+)',S,re.M)==[EP])
ck('generic premises exactly unchanged except range',head.split(' :\n',1)[0].replace('(hui : u i ≤ 5 ∨ u i = 9)','(hui : u i ≤ 3 ∨ u i = 9)')==F.split('theorem physical_reflected_nine_transport\n',1)[1].split(' :\n',1)[0])
ck('complete full1 audit type',example.split('example\n',1)[1].split(' :=\n',1)[0]==head)
ck('actual reflected bits are definitions',all(x in head for x in ['let eta := carry u (L-(i+1))','let theta := carry T (L-(i+1))','let phi := carry R (L-(i+1))']))
ck('actual three bit bounds retained','eta ≤ 1 ∧ theta ≤ 1 ∧ phi ≤ 1' in head)
ck('exact4 5 9 classification','(u i = 4 ∨ u i = 5 ∨ u i = 9)' in head)
ck('existing nine endpoint used once',S.count('ElevenSixFourteenFutureEighthCuts.physical_reflected_nine_transport')==1 and 'hU0 hT0 hUL hUB hTL hTB (Or.inr hnine)' in S)
ck('all four conditional exits explicit',all(x in head for x in ['(u i = 9 →','(u i = 4 → eta = 0 →','(u i = 4 → eta = 1 →','(u i = 5 →']))
ck('four eta1 preserves theta','T i = 10 ∧ R i = theta ∧ carry R (L-i) = 0' in head)
ck('five preserves both actual next bits','T i = 11+eta ∧ R i = 2+2*eta+theta ∧ R i ≤ 5' in head)
ck('two same-width admissible successors',S.count('NormalizationBridge.admissible_next')==2 and 'simpa only [wU] using h' in S and 'simpa only [wT] using h' in S)
ck('all back equations use the same normalized index',all(x in S for x in ['change carry u (L-i) = (u i + eta) / 10 at uBack','change carry T (L-i) = (T i + theta) / 10 at tBack','change carry R (L-i) = (R i + phi) / 10 at rBack']))
helper=S.split('private theorem back_equation',1)[1].split('\ntheorem '+EP,1)[0]
parent_helper=F.split('private theorem back_equation',1)[1].split('\ntheorem physical_reflected_nine_transport',1)[0]
ck('private index adapter byte exact',helper==parent_helper)
ck('only two actual folded emissions',S.count('folded_emission_no_overflow')==2)
ck('new low carry goals explicitly normalized',S.count('change (u i + carry u i) / 10 = 0')==3 and S.count('change (T i + carry T i) / 10')==3)
clean=re.sub(r'/\-.*?\-/','',S,flags=re.S)
ck('no hole native or census',not re.search(r'\b(sorry|admit|unsafe|native_decide|decide|prefixPredecessors|by_contra)\b',clean) and not re.search(r'^\s*axiom\b',clean,re.M))
ck('no canonical attachment or fixed index10',not any(x in head for x in ['Canonical','orbit','Palindrome','18 ≤ L']) and 'actual196' not in S)
notes='''# Generic SAME-row reflected exit transport

Status: authored Lean source only; independent review and original native acceptance pending.

The three next reflected bits are the actual carries eta, theta, and phi. The source does not existentially replace them or assert that every local alternative is globally realizable.

For Ui<=5 the two U emission remainders do not wrap, giving Ti=2Ui+1+eta. The actual T reflected carry is1, so Ti+theta>=10. With eta,theta<=1 this forces Ui>=4. The existing nine transport handles Ui=9 without reproving that case.

| SAME coefficient case | T_i | R_i | Further reflected relation | Next low U/T |
| --- | --- | --- | --- | --- |
| U_i=9 | 9 | 9 | eta=0,theta=1,Rback_i=phi | 1/0 |
| U_i=4,eta=0 | 9 | 9 | theta=1,Rback_i=phi | 0/0 |
| U_i=4,eta=1 | 10 | theta | Rback_i=0 | 0/1 |
| U_i=5 | 11+eta | 2+2eta+theta<=5 | Rback_i=0 | 0/1 |

The two non-nine exits use the exact same U/T no-overflow emissions and R reflected recurrence. In the last two rows phi remains the actual next R carry; no relation phi=Rback_i is added. Only the first two rows preserve that relation.

The generic result has no actual196, future-palindrome, index10 or width18 claim. Root owns its subsequent actual attachment. No finite transition census or trajectory evaluation is used.
'''
(P/'PROOF_NOTES.md').write_text(notes)
prov={'schema':'p196-source-checkpoint-v1','status':'FULL1_SOURCE_AUTHORED_INDEPENDENT_REVIEW_PENDING_NATIVE_PENDING','module':MOD,'source':pin(src),'audit':pin(P/'ImportedAudit.lean.txt'),'metadata':pin(P/'ENDPOINTS.json'),'scope_event':7925,'scope':'Generic SAME-row 4/5/9 reflected exits only; root owns index10 canonical attachment and width18 deduction.','source_owner':'LOCAL_FROZEN_AWAITING_ROOT_PUBLICATION','parent':{'module':'ElevenSixFourteenFutureEighthCuts','source_commit':'f3ad4e2dabbfc046f965cd887daaeb5fed479b06','source':pin(parent),'independent_source_review':pin(ROOT/'future_eighth_cuts/support_source_review.json'),'native_acceptance':None},'reused_private_adapter':{'name':'back_equation','source_body_byte_exact':True,'bytes':len(helper.encode()),'sha256':hashlib.sha256(helper.encode()).hexdigest()},'saved_calculation':pin(ROOT/'r6_reflected_assessment/INDEX10_TRANSITION.md'),'author_static_checks':len(checks),'native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'ref_mutations':0,'p196_status':'UNRESOLVED'}
(P/'PROVENANCE.json').write_text(json.dumps(prov,indent=2,ensure_ascii=False)+'\n')
(P/'STATIC_CHECKS.json').write_text(json.dumps({'status':'AUTHOR_STATIC_CHECKS_ONLY','checks':checks,'count':len(checks),'native_executions':0},indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':prov['status'],'checks':len(checks),'source':pin(src),'audit':pin(P/'ImportedAudit.lean.txt'),'metadata':pin(P/'ENDPOINTS.json'),'provenance':pin(P/'PROVENANCE.json')}))
