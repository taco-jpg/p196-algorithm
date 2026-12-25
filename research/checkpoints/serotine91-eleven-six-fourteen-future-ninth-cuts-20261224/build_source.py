import hashlib,json,pathlib,re
P=pathlib.Path('/workspace/scratch/ab208c869d0b/research_cache/future_ninth_cuts')
parent=(P.parent/'future_eighth_cuts/ElevenSixFourteenFutureEighthCuts.lean.txt').read_text()
old=parent.split('theorem actual196_future_eighth_cuts\n',1)[1].split(' := by\n',1)[0]
params,oldreturn=old.split(' :\n',1);lets,oldconc=oldreturn.split('    (10 ≤ L',1);oldconc='(10 ≤ L'+oldconc
module='P196.Direct196Nongrowth.ElevenSixFourteenFutureNinthCuts';name='actual196_future_ninth_cuts'
head=params+' :\n'+lets+'    ('+oldconc+') ∧\n'+'''    (Q 5 = 16 ∨ Q 5 = 17 →
      12 ≤ L ∧ u 8 = 9 ∧ T 8 = 9 ∧ R 8 = 9 ∧
      carry u (L-9) = 0 ∧ carry T (L-9) = 1 ∧
      carry R (L-9) = Q 5 - 16 ∧
      carry u 9 = 1 ∧ carry T 9 = 0)'''
proof=(P/'ACTUAL_PROOF.txt').read_text()
imports='import P196.Direct196Nongrowth.ElevenSixFourteenIncomingNinth\nimport P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts\n'
opening='''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
source=imports+'\n/-! SAME-row index8 continuation. The entire parent conclusion is retained.\nNo public age, room, or future premise is added. Both source parents and this\ntarget remain contingent on original native verification. -/\nnamespace '+module+'\n'+opening+'\ntheorem '+name+'\n'+head+' := by\n'+proof+'\n#print axioms '+name+'\nend '+module+'\n'
ah='import '+module+'\n'+opening+'\n';ex='example\n'+head+' :=\n  '+module+'.'+name+' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n';audit=ah+ex+'\n#print axioms '+module+'.'+name+'\n';meta={'module':module,'endpoints':[module+'.'+name],'type_examples':[ex],'audit_header':ah,'audit_layout':'batched'}
for n,t in [('ElevenSixFourteenFutureNinthCuts.lean.txt',source),('ImportedAudit.lean.txt',audit),('ENDPOINTS.json',json.dumps(meta,indent=2,ensure_ascii=False)+'\n')]:
 (P/n).write_text(t);print(json.dumps({'path':n,'bytes':len(t.encode()),'sha256':hashlib.sha256(t.encode()).hexdigest()}))
assert head.split(' :\n',1)[0]==params
assert oldconc in head
assert len(re.findall(r'(?m)^theorem ',source))==1
assert not re.search(r'\b(sorry|admit|unsafe|native_decide|by_contra)\b',source)
assert re.search(r'(?m)^example\n(.*?) :=\n',audit,re.S).group(1)==head
