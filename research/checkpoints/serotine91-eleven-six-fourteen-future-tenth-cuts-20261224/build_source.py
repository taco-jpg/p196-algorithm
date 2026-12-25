import hashlib,json,pathlib,re
P=pathlib.Path('/workspace/scratch/ab208c869d0b/research_cache/future_tenth_cuts')
parent=(P.parent/'future_ninth_cuts/ElevenSixFourteenFutureNinthCuts.lean.txt').read_text()
old=parent.split('theorem actual196_future_ninth_cuts\n',1)[1].split(' := by\n',1)[0]
params,oldreturn=old.split(' :\n',1)
marker='    let Q := nextColumns R L\n'
lets,oldconc=oldreturn.split(marker,1);lets+=marker;oldconc=oldconc.removeprefix('    ')
module='P196.Direct196Nongrowth.ElevenSixFourteenFutureTenthCuts'
head=params+' :\n'+lets+'    ('+oldconc+') ∧\n'+'''    (Q 5 = 16 ∨ Q 5 = 17 →
      16 ≤ L ∧ u 9 = 9 ∧ T 9 = 9 ∧ R 9 = 9 ∧
      carry u (L-10) = 0 ∧ carry T (L-10) = 1 ∧
      carry R (L-10) = Q 5 - 16 ∧
      carry u 10 = 1 ∧ carry T 10 = 0)'''
width=(P/'WIDTH_LEMMA.lean.txt').read_text()
generic=width.split('theorem reflected_nine_block_width\n',1)[1].split(' := by\n',1)[0]
proof=(P/'ACTUAL_PROOF.txt').read_text()
imports='import P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth\nimport P196.Direct196Nongrowth.ElevenSixFourteenFutureNinthCuts\n'
opening='''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
source=imports+'\n/-! SAME-row index9 continuation with actual reflection and center parity.\nThe entire prior conclusion is retained, with no extra public premise.\nSource parents and target remain contingent on original native verification. -/\nnamespace '+module+'\n'+opening+'\n'+width+'\ntheorem actual196_future_tenth_cuts\n'+head+' := by\n'+proof+'\n#print axioms reflected_nine_block_width\n#print axioms actual196_future_tenth_cuts\nend '+module+'\n'
ah='import '+module+'\n'+opening+'\n'
ex1='example\n'+generic+' :=\n  '+module+'.reflected_nine_block_width u L hu hL hu5 hu6 hu7 hu8\n'
ex2='example\n'+head+' :=\n  '+module+'.actual196_future_tenth_cuts t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
endpoints=[module+'.reflected_nine_block_width',module+'.actual196_future_tenth_cuts']
audit=ah+ex1+'\n'+ex2+'\n'+'\n'.join('#print axioms '+e for e in endpoints)+'\n'
meta={'module':module,'endpoints':endpoints,'type_examples':[ex1,ex2],'audit_header':ah,'audit_layout':'batched'}
checks={'actual_premises_exact':head.split(' :\n',1)[0]==params,'entire_parent_conclusion_retained':oldconc in head,'full2':len(re.findall(r'(?m)^theorem ',source))==2,'no_holes_or_native_execution':not re.search(r'\b(sorry|admit|unsafe|native_decide|by_contra)\b',source),'audit_types_exact':[generic,head]==re.findall(r'(?ms)^example\n(.*?) :=\n',audit),'one_generic_transport_reuse':source.count('physical_reflected_nine_transport')==1,'no_extra_actual_width_premise':'(hL : 6 ≤ L)' in params and '(hL : 12 ≤ L)' not in params}
assert all(checks.values()),checks
def pin(s):return {'bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest()}
provenance={'status':'FULL2_SOURCE_INDEPENDENT_REVIEW_PENDING_NATIVE_PENDING','module':module,'source':pin(source),'audit':pin(audit),'scope':'Whole FutureNinth retained. Exact original current6/14 clock000100/palindrome premises imply Q5=16/17 => L>=16,U9=T9=R9=9,actual reflected cuts10=(0,1,Q5-16),lowU10=1,lowT10=0.','width_argument':'Actual reflection excludes L12/L14 against U5=14; center parity excludes L13/L15. No actual public width premise is added.','parents':[{'module':'ElevenSixFourteenIncomingTenth','source_sha256':'7407bf77d4abec5191428665d3ee39628b83f5d0348b2dc8585cacf4e17e8049','status':'SOURCE_REVIEWED_NATIVE_PENDING'},{'module':'ElevenSixFourteenFutureNinthCuts','source_commit':'f3ad4e2dabbfc046f965cd887daaeb5fed479b06','source_sha256':'345a6e1202dc5af8fdf439f0fa6c76d87e47a4c97cbb6e0751f414c330da3d85','status':'SOURCE_REVIEWED_NATIVE_PENDING'}],'author_checks':len(checks),'native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'p196_status':'UNRESOLVED'}
for name,text in [('ElevenSixFourteenFutureTenthCuts.lean.txt',source),('ImportedAudit.lean.txt',audit),('ENDPOINTS.json',json.dumps(meta,indent=2,ensure_ascii=False)+'\n'),('PROVENANCE.json',json.dumps(provenance,indent=2)+'\n'),('STATIC_CHECKS.json',json.dumps(checks,indent=2)+'\n')]:
 (P/name).write_text(text);print(json.dumps({'path':name,**pin(text)}))
