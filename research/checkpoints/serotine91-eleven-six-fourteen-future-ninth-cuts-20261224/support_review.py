from pathlib import Path
import json, hashlib, re
ROOT=Path('/workspace/scratch/ab208c869d0b/research_cache')
P=ROOT/'future_ninth_cuts'
S=(P/'ElevenSixFourteenFutureNinthCuts.lean.txt').read_text()
A=(P/'ImportedAudit.lean.txt').read_text()
M=json.loads((P/'ENDPOINTS.json').read_text())
F=(ROOT/'future_eighth_cuts/ElevenSixFourteenFutureEighthCuts.lean.txt').read_text()
I=(ROOT/'incoming_ninth/ElevenSixFourteenIncomingNinth.lean.txt').read_text()
MODULE='P196.Direct196Nongrowth.ElevenSixFourteenFutureNinthCuts'
checks=[]
def pin(p):
 p=Path(p);b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'gitblob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(name,c,evidence):
 assert c,name
 checks.append({'check':name,'pass':True,'evidence':evidence})
def header(s,n):return s.split('theorem '+n+'\n',1)[1].split(' := by\n',1)[0]
sp=pin(P/'ElevenSixFourteenFutureNinthCuts.lean.txt');ap=pin(P/'ImportedAudit.lean.txt')
check('source pin',sp['bytes']==3656 and sp['sha256']=='345a6e1202dc5af8fdf439f0fa6c76d87e47a4c97cbb6e0751f414c330da3d85',sp)
check('audit pin',ap['bytes']==2222 and ap['sha256']=='9c28af72047c975f6de419a779b83b249c7a1efdcff51919378018107577dbe7',ap)
check('one public endpoint',re.findall(r'^theorem (\w+)',S,re.M)==['actual196_future_ninth_cuts'] and M['endpoints']==[MODULE+'.actual196_future_ninth_cuts'],'Full1 contains exactly the intended actual consumer.')
h=header(S,'actual196_future_ninth_cuts')
check('full expanded intended type',M['type_examples'][0].split('example\n',1)[1].split(' :=\n',1)[0]==h,'Complete source header matches the full audit example, including the entire nested parent conclusion.')
check('exact batched audit regeneration',M['audit_header']+'\n'.join(M['type_examples'])+'\n'+''.join('#print axioms '+e+'\n' for e in M['endpoints'])==A and M['audit_layout']=='batched','One complete type check and one axiom query; no abbreviation hides parent clauses.')
check('exact direct imports',re.findall(r'^import (.+)$',S,re.M)==['P196.Direct196Nongrowth.ElevenSixFourteenIncomingNinth','P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts'],'Existing scalar transport is imported; no new graph/projection dependency.')
old=header(F,'actual196_future_eighth_cuts');op,orr=old.split(' :\n',1);np,nrr=h.split(' :\n',1)
check('identical actual premises',op==np,'All original current6/14, Canonical, width>=6, six symbolic carry bits, and palindrome-at-t+7 premises are byte-identical.')
lets,conc=orr.split('    (10 ≤ L',1);conc='    (10 ≤ L'+conc
check('whole parent first conjunct',nrr.startswith(lets+'    ('+conc.strip()+') ∧\n'),'Complete FutureEighth statement retained verbatim within one additional pair of parentheses.')
check('single same-row parent call',S.count('ElevenSixFourteenFutureEighthCuts.actual196_future_eighth_cuts')==1 and 't d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal' in S,'No replacement current row or newly selected canonical witness.')
check('correct inherited U6 projections','(hparent.1.2.2.2.1 h16).1' in S and '(hparent.1.2.2.2.2 h17).1' in S,'The first parent conjunct is FutureSeventh; its last two conditional clauses supply U6=9.')
check('complete index7 tuple retained','obtain ⟨_hL11,hu7,_hT7,_hR7,hUB8,hTB8,hRB8,hUL8,hTL8⟩ := hparent.2 hhigh' in S,'Exactly nine inherited values: width,U7,T7,R7,three reflected bits,two low bits. Only width and T7/R7 are not reused.')
ih=header(I,'actual196_ninth_restriction')
check('incoming API matches same U6/U7','(hu6 : columnSum d L 6 = 9)' in ih and '(hu7 : columnSum d L 7 = 9)' in ih and '12 ≤ L ∧ (columnSum d L 8 ≤ 3 ∨ columnSum d L 8 = 9)' in ih,'Exact root-reviewed IncomingNinth public source supplies the required width and disjunction.')
check('single same-row incoming call',S.count('ElevenSixFourteenIncomingNinth.actual196_ninth_restriction t d L hd hL hp hu6 hu7')==1,'Uses the original d,L and inherited actual coefficients; no age/room premise is added.')
check('correct generic parameter binding','u L 8 hu (by omega) hcU hcT hUL8 hUB8 hTL8 hTB8 hIncoming' in S,'Generic i=8 gets the same U/T nonoverflow bits, low1/0 and reflected0/1 cuts, and the actual U8<=3 or9 disjunction.')
check('generic scalar proof reused once',S.count('ElevenSixFourteenFutureEighthCuts.physical_reflected_nine_transport')==1 and 'private theorem' not in S,'No duplicate scalar theorem or new inverse evaluation.')
check('actual admissibility from supplied row','NormalizationBridge.canonical_admissible (orbit 196 t) d L hd' in S,'Exact accepted Foundation bridge; 8<L follows from the returned L>=12.')
check('complete generic result tuple','obtain ⟨hu8,hUB9,hT8,hTB9,hR8,hRBEq,hUL9,hTL9⟩ := hTransport' in S,'All eight generic transport outputs are retained and correctly ordered.')
check('all reflected alias indices explicit',all(x in S for x in ['change carry u (L-9) = 0 at hUB9','change carry T (L-9) = 1 at hTB9','change carry R (L-8) = carry R (L-9) at hRBEq','change carry R (L-8) = Q 5 - 16 at hRB8']),'The final equality uses the same normalized Rback8 expression on both hypotheses.')
check('exact actual result assembly','exact ⟨hL12,hu8,hT8,hR8,hUB9,hTB9,by omega,hUL9,hTL9⟩' in S,'L>=12,U8=T8=R8=9, reflected9=(0,1,Q5-16), lowU9=1 and lowT9=0.')
check('Q15 branch untouched',nrr.count('Q 5 = 15')==1 and nrr.count('Q 5 = 16 ∨ Q 5 = 17 →')==2,'The new conditional has exactly the old high-case antecedent; no new assertion is attached to Q5=15.')
clean=re.sub(r'/\-.*?\-/','',S,flags=re.S)
check('no placeholders or extra evaluation',not re.search(r'\b(sorry|admit|unsafe|native_decide|decide|by_contra|prefixPredecessors)\b',clean) and not re.search(r'^\s*axiom\b',clean,re.M),'No proof process, enumerator, or unverified axiom is introduced.')
review={'schema':'p196-static-source-api-review-v1','status':'PASS_STATIC_SOURCE_API_FULL1_SAME_ROW_INDEX8_CONSUMER_NO_NATIVE','reviewer':'support_witness_lean','source_author':'root','source_owner':'LOCAL_FROZEN_AWAITING_ROOT_PUBLICATION','module':MODULE,'source':sp,'audit':ap,'metadata':pin(P/'ENDPOINTS.json'),'provenance':pin(P/'PROVENANCE.json'),'checks':checks,'check_count':len(checks),'mathematical_findings':[
 'The conditional parent first determines U6=9 and gives U7=9 together with the exact actual low/reflected carries at8.',
 'IncomingNinth uses those same coefficients to provide L>=12 and U8<=3 or9; thus the already-reviewed generic i=8 theorem applies without any new public assumption.',
 'The generic preserves the R reflected bit from8 to9. The inherited value Q5-16 therefore remains exact, including the distinction between Q5=16 and17.'
 ],'parents':[{'module':'ElevenSixFourteenIncomingNinth','source':pin(ROOT/'incoming_ninth/ElevenSixFourteenIncomingNinth.lean.txt'),'review':pin(ROOT/'incoming_ninth/root_source_review.json'),'native_acceptance':None},{'module':'ElevenSixFourteenFutureEighthCuts','source':pin(ROOT/'future_eighth_cuts/ElevenSixFourteenFutureEighthCuts.lean.txt'),'review':pin(ROOT/'future_eighth_cuts/support_source_review.json'),'native_acceptance':None}],'source_edits_requested':[],'native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'ref_mutations':0,'scope_limit':'Thin source/API/full-type review only; source parents and this target remain uncompiled. No original196 closure is claimed.'}
out=P/'support_source_review.json';out.write_text(json.dumps(review,indent=2,ensure_ascii=False)+'\n');print(json.dumps({'status':review['status'],'checks':len(checks),'review':pin(out)}))
