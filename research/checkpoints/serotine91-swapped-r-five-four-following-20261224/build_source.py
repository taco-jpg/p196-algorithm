from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
W=Path('/workspace/scratch/ab208c869d0b')
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
parentPath=W/'research_cache/swapped_r_five_return/ElevenSixFourteenSwappedRFiveNineReturn.lean.txt'
parent=parentPath.read_text()
parentMeta=json.loads((parentPath.parent/'ENDPOINTS.json').read_text())
fourPath=W/'research_cache/q_four_tail_step/Q1127161716FourTailStep.lean.txt'
four=fourPath.read_text()
centerPath=W/'research_cache/swapped_r_nine_run/context/OrdinaryNineExitCenter.lean.txt'
center=centerPath.read_text()
module='P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing'
name='same_rows_five_following_four_or_nine'
def declaration(src,name):
 start=src.index('theorem '+name)
 return src[start:src.index(' := by',start)]
oldHead=declaration(parent,'same_rows_five_nine_returns_original_state')
oldParams,oldConclusion=oldHead.split(' :\n',1)
newParams=oldParams.replace('same_rows_five_nine_returns_original_state',name,1)
fourHead=declaration(four,'growth_two_nongrowths_four_tail_step')
fourBody=fourHead.split(' :\n',1)[1].strip()
fourDef='def FourTailPoint (q : Nat → Nat) (L i : Nat) : Prop :=\n    '+fourBody+'\n\n'
rowData=[(5,11,2,5,0,0,1),(5,11,3,6,0,1,0),(5,11,3,7,0,1,1),(5,12,4,9,1,0,1),(6,13,7,14,0,1,0),(6,13,7,15,0,1,1),(6,14,8,16,1,0,0)]
rowTerms=['u m','T m','R m','Q m','eta','theta','phi']
rows=' ∨\n    '.join('('+' ∧ '.join(f'{v}={n}' for v,n in zip(rowTerms,row))+')' for row in rowData)
outputBody='''  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(m+1))
  let theta := carry T (L-(m+1))
  let phi := carry R (L-(m+1))
  ('''+rows+''') ∧
  (u m=5 ∨ u m=6) ∧
  carry u (m+1)=0 ∧ carry T (m+1)=1 ∧ carry R (m+1)=0 ∧
  eta≤1 ∧ theta≤1 ∧ phi≤1'''
outputDef='def FiveFourOutputProfile (u : Nat → Nat) (L m : Nat) : Prop :=\n'+outputBody+'\n\n'
nextBody='''  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := (i+1)+1
  let m := j+1
  m<A ∧ m<L ∧ Q j=4 ∧
  carry u m=1 ∧ carry u (L-m)=0 ∧
  carry T m=0 ∧ carry T (L-m)=1 ∧
  carry R m=0 ∧ carry R (L-m)=0 ∧
  FourTailPoint Q L m ∧ FiveFourOutputProfile u L m ∧
  e m=u m+5 ∧ carry e m=0 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1 ∧
  carry a m=1 ∧ a m=u m+9*carry a (A-m) ∧
  carry a (m+1)=carry a (A-m) ∧ carry a (A-m)≤1'''
nextDef='def FiveFourNextProfile (a e u : Nat → Nat) (A E L i : Nat) : Prop :=\n'+nextBody+'\n\n'
helpers=parent[parent.index('private theorem back_equation'):parent.index('private theorem middle_phase_of_nine')]
ordinary=center[center.index('private theorem ordinary_exit_profile'):center.index('theorem ordinary_nine_exit_center_restriction')]
imports=['P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn','P196.Direct196Nongrowth.Q1127161716FourTailStep','P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion']
opens='''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
'''
options='''set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
newConclusion='''    ('''+oldConclusion.strip()+''') ∧
    (let Q := nextColumns (nextColumns (nextColumns u L) L) L
     let j := (i+1)+1
     (Q j=4 ∨ Q j=9) ∧ (Q j=4 → FiveFourNextProfile a e u A E L i))'''
newHead=newParams+' :\n'+newConclusion
source='\n'.join('import '+x for x in imports)+'\n\n/-! Preserve the complete modified-U5 return parent. The Q2 branch is excluded\nusing its next interior ordinary point. Q4 retains seven correlated SAME-row\noutputs, the complete accepted four-tail profile and both actual A aliases. -/\nnamespace '+module+'\n'+opens+options+'\n'+helpers+ordinary+fourDef+outputDef+nextDef+(B/'seven_scalar.lean.txt').read_text().rstrip()+'\n\n'+(B/'physical_helpers.lean.txt').read_text().rstrip()+'\n\n'+newHead+(B/'public_proof.lean.txt').read_text().rstrip()+'\n\n#print axioms '+module+'.'+name+'\n\nend '+module+'\n'
# Extract the entire already-expanded parent example, preserving every binder.
oldEx=parentMeta['type_examples'][0].split(' := by',1)[0]
start=oldEx.index('(hProfile :');depth=0;end=None
for pos in range(start,len(oldEx)):
 if oldEx[pos]=='(':depth+=1
 elif oldEx[pos]==')':
  depth-=1
  if depth==0:end=pos+1;break
assert end is not None
oldExParams=oldEx[:end]
tail=oldEx[end:].strip();assert tail.startswith(':')
oldExConclusion=tail[1:].strip()
def bind(body,bindings):
 return '(\n'+'\n'.join('let '+key+' := '+value+';' for key,value in bindings)+'\n'+body+'\n)'
expandedNext=nextBody.replace('FourTailPoint Q L m',bind(fourBody,[('q','Q'),('L','L'),('i','m')])).replace('FiveFourOutputProfile u L m',bind(outputBody,[('u','u'),('L','L'),('m','m')]))
example=oldExParams+' :\n    ('+oldExConclusion+') ∧\n    (let Q := nextColumns (nextColumns (nextColumns u L) L) L\n     let j := (i+1)+1\n     (Q j=4 ∨ Q j=9) ∧ (Q j=4 → '+bind(expandedNext,[('a','a'),('e','e'),('u','u'),('A','A'),('E','E'),('L','L'),('i','i')])+')) := by\n  exact '+module+'.'+name+' a e u A E L i ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile\n'
auditHeader='import '+module+'\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n'
axioms='#print axioms '+module+'.'+name+'\n'
audit=auditHeader+example+'\n'+axioms
assert audit==auditHeader+example.rstrip()+'\n\n'+axioms
metadata={'schema':'serotine91-five-four-following-endpoints-v1','status':'SOURCE_ONLY_INDEPENDENT_REVIEW_PENDING','module':module,'imports':imports,'endpoints':[module+'.'+name],'audit_layout':'batched','audit_header':auditHeader,'type_examples':[example],'source':{'path':'ElevenSixFourteenSwappedRFiveFourFollowing.lean.txt',**pin(source)},'audit':{'path':'ImportedAudit.lean.txt',**pin(audit)}}
checks=[('public_parameters_byte_exact_to_parent',newParams.replace(name,'same_rows_five_nine_returns_original_state',1)==oldParams),('whole_parent_conclusion_first',oldConclusion.strip() in newConclusion),('whole_expanded_parent_type',oldExConclusion in example),('whole_expanded_parent_binders',example.startswith(oldExParams)),('four_tail_complete_type_exact',fourBody in fourDef and fourBody in example),('seven_rows_exact',all(' ∧ '.join(f'{v}={n}' for v,n in zip(rowTerms,row)) in outputBody for row in rowData)),('copied_back_growth_helpers',helpers in source),('copied_ordinary_profile',ordinary in source),('q2_uses_public_wrapper','Q1127161716OrdinaryTwoExitExclusion.ordinary_two_exit_impossible' in source),('four_tail_uses_accepted_endpoint','Q1127161716FourTailStep.growth_two_nongrowths_four_tail_step' in source),('original_return_reused','have hParent := same_rows_five_nine_returns_original_state' in source),('one_public_endpoint',len(re.findall(r'^theorem ',source,re.M))==1),('audit_all_named_predicates_expanded',all(x not in example for x in ['FiveFollowingProfile','FiveNineReturnProfile','NineRunState','OrdinaryNinePorts','OrdinaryNineStepProfile','FourTailPoint','FiveFourOutputProfile','FiveFourNextProfile'])),('both_audit_renderers_equal',audit==auditHeader+example.rstrip()+'\n\n'+axioms),('no_sorry_admit_or_axiom_declaration',not re.search(r'\b(sorry|admit)\b|^axiom ',source,re.M)),('no_new_native_runs',True)]
assert all(v for _,v in checks),[k for k,v in checks if not v]
provenance={'parent_source':{'path':str(parentPath.relative_to(W)),**pin(parent)},'parent_source_packet':'4e469d3573aacf27cc63099df2b7fa5ce5c99b3a','parent_local_pass_packet':'de4fc54d3738f561166d8f9b2d12a5cffa0166ec','parent_canonical_acceptance':False,'q2_core_packet':'76cb9cdf66c00ee969e87184523df206983b1f61','ordinary_q2_wrapper_packet':'ea70d8a119879f94f2e2e34e5feffa88a4cb3886','four_tail_source':{'path':str(fourPath.relative_to(W)),**pin(four)},'four_tail_genuine_carrier':'8ec042457553bbee23450187cd3960d220b641c6','back_growth_helpers':pin(helpers),'ordinary_exit_helper':pin(ordinary),'new_native_runs':0,'assignment_searches':0,'retained_parent_contract':'Entire existing FiveFollowingProfile and conditional Q9 return. Public premises unchanged. Q2 excluded only through derived interior m<L; Q4 adds seven exact output rows and actual E/A correlations. All separate U4 exits remain in their own unchanged parent.'}
files={'ElevenSixFourteenSwappedRFiveFourFollowing.lean.txt':source,'ImportedAudit.lean.txt':audit,'ENDPOINTS.json':json.dumps(metadata,ensure_ascii=False,indent=2)+'\n','PROVENANCE.json':json.dumps(provenance,ensure_ascii=False,indent=2)+'\n','AUTHOR_CHECKS.json':json.dumps({'status':'STATIC_PASS_NO_NATIVE','count':len(checks),'checks':[{'name':k,'pass':v} for k,v in checks]},indent=2)+'\n','context/FiveNineReturn.lean.txt':parent,'context/FiveNineReturn.ENDPOINTS.json':(parentPath.parent/'ENDPOINTS.json').read_text(),'context/FourTailStep.accepted.lean.txt':four,'context/OrdinaryNineExitCenter.accepted.lean.txt':center}
for n,s in files.items():
 dst=B/n;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_text(s)
print(json.dumps({'source':pin(source),'audit':pin(audit),'metadata':pin(files['ENDPOINTS.json']),'checks':len(checks)}))
