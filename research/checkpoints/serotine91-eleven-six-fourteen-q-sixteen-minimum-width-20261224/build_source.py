from pathlib import Path
import json,hashlib,re
root=Path(__file__).resolve().parent
parent=(root.parent/'q_sixteen_tail_attachment/ElevenSixFourteenQSixteenTailAttachment.lean.txt').read_text()
central=(root.parent/'q16_central_width/Q1127161716CentralWidth.lean.txt').read_text()
oldname='actual196_q_sixteen_tail_attachment'
start=parent.index('theorem '+oldname+'\n')+len('theorem '+oldname+'\n')
end=parent.index(' := by\n',start)
header=parent[start:end]
lp=header.index('    let u :=');cp=header.index('    (\n',lp)
parameters,lets,old_result=header[:lp],header[lp:cp],header[cp:]
newname='actual196_q_sixteen_minimum_width'
newheader=parameters+lets+'    (\n'+old_result+'\n    ) ∧ (Q 5 = 16 → 23 ≤ L)'
pstart=parent.index('  have hhigh :',end);pend=parent.index('  have hphysical',pstart)
prefix=parent[pstart:pend]
args='t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal'
body='''  have hsaved := ElevenSixFourteenQSixteenTailAttachment.actual196_q_sixteen_tail_attachment
    '''+args+'''
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-11)
  let theta := carry T (L-11)
  let phi := carry R (L-11)
  refine ⟨hsaved,?_⟩
  intro h16
  by_cases hwide : 23 ≤ L
  · exact hwide
  · have hparent := hsaved.1
    have hwidth := hsaved.2.1
    have hattachment := hsaved.2.2 h16
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
'''+''.join('  '+line+'\n' for line in prefix.rstrip().splitlines())+'''    have hsmall := hattachment.1.2.1
    change (∀ i, i < L+1 → W i ≤ 9) at hsmall
    have hpositive := hattachment.2.1
    change 1 ≤ Q 10 at hpositive
    have hcentral : L = 21 ∨ L = 22 := by omega
    have hz := Q1127161716CentralWidth.physical_width21_or22_forces_zero_tenth
      Q L hQ (by omega) hcQ hcS hcZ hprefix hsmall hcentral
    omega
'''
module='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenMinimumWidth'
options='''open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
source='import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenTailAttachment\nimport P196.Direct196Nongrowth.Q1127161716CentralWidth\n\nnamespace '+module+'\n'+options+'\ntheorem '+newname+'\n'+newheader+' := by\n'+body+'\n#print axioms '+newname+'\nend '+module+'\n'
audit_header='import '+module+'\n'+options+'\n'
example='example\n'+newheader+' :=\n  '+module+'.'+newname+' '+args+'\n'
audit=audit_header+example.rstrip()+'\n\n#print axioms '+module+'.'+newname+'\n'
meta={'module':module,'endpoints':[module+'.'+newname],'type_examples':[example],'audit_header':audit_header,'audit_layout':'batched'}
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
checks={'exact_parent_source':pin(parent)['sha256']=='17cc9aca239a3d9ebee385f8e2ac72213d3a17ce69577d118d040427d778f041','exact_central_source':pin(central)['sha256']=='c7e5e3f28744e32c7e542961f27a5511d08cd8b3f1a4aa064ee53b61c510f2bc','original_public_parameters_unchanged':newheader.startswith(parameters+lets),'entire_parent_conclusion_retained':old_result in newheader,'complete_same_row_prefix_block_reused':''.join('  '+line+'\n' for line in prefix.rstrip().splitlines()) in source,'no_holes':not re.search(r'\b(sorry|admit|axiom)\b',source),'positive_tenth_consumed':'change 1 ≤ Q 10 at hpositive' in source,'central_bound_from_parent_width':'have hcentral : L = 21 ∨ L = 22 := by omega' in source}
assert all(checks.values())
provenance={'status':'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_ORIGINAL_NATIVE','source_author':'root','source':pin(source),'audit':pin(audit),'parents':[{'module':'P196.Direct196Nongrowth.ElevenSixFourteenQSixteenTailAttachment','source':pin(parent),'source_status':'INDEPENDENT_PASS42_PLUS12_NATIVE_PENDING','commit_binding':'PARENT_SOURCE_INCLUDED_IN_SAME_NEXT_ROOT_CHECKPOINT'},{'module':'P196.Direct196Nongrowth.Q1127161716CentralWidth','source':pin(central),'source_status':'INDEPENDENT_PASS31_PLUS12_NATIVE_PENDING','commit_binding':'PARENT_SOURCE_INCLUDED_IN_SAME_NEXT_ROOT_CHECKPOINT'}],'exact_reused_prefix_block':pin(prefix),'native_executions':0,'meaning':'Original actual196 current6/14, clock000100 and palindrome(t+7): retain the entire tail attachment, and strengthen the Q5=16 branch from width>=21 to width>=23. No additional public premise.'}
files={'ElevenSixFourteenQSixteenMinimumWidth.lean.txt':source,'ImportedAudit.lean.txt':audit,'ENDPOINTS.json':json.dumps(meta,indent=2,ensure_ascii=False)+'\n','STATIC_CHECKS.json':json.dumps({'status':'AUTHOR_STRUCTURAL_ONLY','checks':checks},indent=2)+'\n','PROVENANCE.json':json.dumps(provenance,indent=2)+'\n'}
for n,s in files.items():(root/n).write_text(s)
print(json.dumps({n:pin(s) for n,s in files.items()},indent=2))
