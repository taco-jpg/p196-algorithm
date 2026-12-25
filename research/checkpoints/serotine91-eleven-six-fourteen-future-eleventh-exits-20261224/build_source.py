import hashlib,json,pathlib,re
P=pathlib.Path('/workspace/scratch/ab208c869d0b/research_cache/future_eleventh_exits')
parent=(P.parent/'future_tenth_cuts/ElevenSixFourteenFutureTenthCuts.lean.txt').read_text()
old=parent.split('theorem actual196_future_tenth_cuts\n',1)[1].split(' := by\n',1)[0]
params,oldreturn=old.split(' :\n',1);marker='    let Q := nextColumns R L\n'
lets,oldconc=oldreturn.split(marker,1);lets+=marker;oldconc=oldconc.removeprefix('    ')
gsource=(P.parent/'reflected_exit_transport/ElevenSixFourteenReflectedExitTransport.lean.txt').read_text()
gh=gsource.split('theorem physical_reflected_five_nine_transport\n',1)[1].split(' := by\n',1)[0]
gc=gh.split('    let phi := carry R (L-(i+1))\n',1)[1].removeprefix('    ')
gc=re.sub(r'\bi\b','10',gc).replace('L-(10+1)','L-11').replace('(10+1)','11')
module='P196.Direct196Nongrowth.ElevenSixFourteenFutureEleventhExits'
head=params+' :\n'+lets+'''    let eta := carry u (L-11)
    let theta := carry T (L-11)
    let phi := carry R (L-11)
    ('''+oldconc+') ∧\n    (Q 5 = 16 ∨ Q 5 = 17 →\n      18 ≤ L ∧ ('+gc+') ∧\n'+'''      carry R (L-10) = Q 5 - 16 ∧
      (u 10 = 5 → Q 5 = 16) ∧
      (u 10 = 4 → eta = 1 → Q 5 = 16) ∧
      (Q 5 = 17 →
        eta = 0 ∧ theta = 1 ∧ phi = 1 ∧ T 10 = 9 ∧ R 10 = 9 ∧
        carry T 11 = 0 ∧
        ((u 10 = 4 ∧ carry u 11 = 0) ∨ (u 10 = 9 ∧ carry u 11 = 1))))'''
width=(P/'WIDTH_LEMMA.lean.txt').read_text();generic=width.split('theorem reflected_exit_width\n',1)[1].split(' := by\n',1)[0]
proof=(P/'ACTUAL_PROOF.txt').read_text()
imports='import P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh\nimport P196.Direct196Nongrowth.ElevenSixFourteenFutureTenthCuts\nimport P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport\n'
opening='''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
source=imports+'\n/-! SAME canonical index10 exits; actual reflection excludes widths16/17.\nThe whole parent and complete generic carry correlations are retained.\nNo original public premise is added; new source claims await native verification. -/\nnamespace '+module+'\n'+opening+'\n'+width+'\ntheorem actual196_future_eleventh_exits\n'+head+' := by\n'+proof+'\n#print axioms reflected_exit_width\n#print axioms actual196_future_eleventh_exits\nend '+module+'\n'
ah='import '+module+'\n'+opening+'\n'
ex1='example\n'+generic+' :=\n  '+module+'.reflected_exit_width u L hu hL hu5 hu8 h10\n'
ex2='example\n'+head+' :=\n  '+module+'.actual196_future_eleventh_exits t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
ends=[module+'.reflected_exit_width',module+'.actual196_future_eleventh_exits']
audit=ah+ex1+'\n'+ex2+'\n'+'\n'.join('#print axioms '+x for x in ends)+'\n'
meta={'module':module,'endpoints':ends,'type_examples':[ex1,ex2],'audit_header':ah,'audit_layout':'batched'}
checks={'actual_premises_identical':head.split(' :\n',1)[0]==params,'whole_parent_retained':oldconc in head,'whole_generic_correlations_retained':gc in head,'two_full_types':len(re.findall(r'(?m)^theorem ',source))==2,'complete_audit_types':[generic,head]==re.findall(r'(?ms)^example\n(.*?) :=\n',audit),'no_holes_or_extra_execution':not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b',source),'generic_called_once':source.count('physical_reflected_five_nine_transport')==1,'supplied_canonical_row_reused':'t d L hd hL hp hu6 hu7 hu8 hu9' in source,'width16_17_derived':'(hL : 16 ≤ L)' not in params,'no_five_exclusion_claim':'(u 10 = 5 → Q 5 = 16)' in head}
assert all(checks.values()),checks
def pin(s):return {'bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest()}
provenance={'status':'FULL2_SOURCE_INDEPENDENT_REVIEW_PENDING_NATIVE_PENDING','module':module,'source':pin(source),'audit':pin(audit),'scope':'Exact original actual6/14 clock000100/palindrome premises retain whole FutureTenth. Q5=16/17 gives L>=18 and the complete actual index10 generic exit tuple. U10=5 or U10=4 with actual eta1 forces Q5=16. Q5=17 forces eta0/theta1/phi1,T10=R10=9,lowT11=0 and correlated (U10,lowU11)=(4,0) or(9,1).','width_argument':'At L16, reflection forces U10=U5=14 against the incoming range. At L17, central U8=9 violates actual even-center parity.','parents':[{'module':'ElevenSixFourteenIncomingEleventh','source_commit':'8aca8ca6f2eff2ac5f3ec593fe6edf1f43a95e2e','source_sha256':'9107d5f9ea9c54bb7033562d629cad4feb2eebd859bcb1c06ecf527182afa143'},{'module':'ElevenSixFourteenFutureTenthCuts','source_commit':'8aca8ca6f2eff2ac5f3ec593fe6edf1f43a95e2e','source_sha256':'3b1833806df3e0f8712a5c09fc14e571460814665a35b332ed9106e08144174d'},{'module':'ElevenSixFourteenReflectedExitTransport','source_sha256':'550e532c608a97090444f0daf74e333a5f0d03680ebf220103a386f8a2251637','local_independent_review_sha256':'8c9d57ba9caa0e02673a2a907c8a22ebc1e4f8e909b4ab25d93f51602053279c'}],'author_checks':len(checks),'native_executions':0,'new_inverse_queries':0,'new_orbit_evaluations':0,'p196_status':'UNRESOLVED','coordination':{'root_owns_actual_attachment':True,'generic_scope_event':7925,'peer_owned_inventory_reply':7904}}
for name,text in [('ElevenSixFourteenFutureEleventhExits.lean.txt',source),('ImportedAudit.lean.txt',audit),('ENDPOINTS.json',json.dumps(meta,indent=2,ensure_ascii=False)+'\n'),('PROVENANCE.json',json.dumps(provenance,indent=2)+'\n'),('STATIC_CHECKS.json',json.dumps(checks,indent=2)+'\n')]:
 (P/name).write_text(text);print(json.dumps({'path':name,**pin(text)}))
