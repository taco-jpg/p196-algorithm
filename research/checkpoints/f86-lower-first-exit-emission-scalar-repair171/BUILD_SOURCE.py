from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parent;P=ROOT/'packet'
OLD=Path('/workspace/scratch/uniform-lower-carrier-first-exit-canonical-retry171/source')
def pin(text):
 b=text.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
old=(OLD/'LowerFirstExitCarryPorts.lean').read_text()
audit=(OLD/'LowerFirstExitCarryPortsAudit.lean').read_text()
anchor='  have uBound : U (j + 1) ≤ 9 := by omega\n'
cases='''  have pNextCases :
      (P (j + 1) ≤ 8 ∧ carry P (W - (j + 1)) = 0 ∧
        U (j + 1) = P (j + 1) + 1) ∨
      (P (j + 1) = 9 ∧ U (j + 1) ≤ 1) ∨
      (P (j + 1) = 10 ∧ U (j + 1) = 2) := by
    by_cases low : P (j + 1) ≤ 8
    · have lowSmall : P (j + 1) + 1 < 10 := by omega
      have highSmall : P (j + 1) + carry P (W - (j + 2)) < 10 := by omega
      have backZero : carry P (W - (j + 1)) = 0 := by
        rw [pHigh, Nat.div_eq_of_lt highSmall]
      have emitted := emitP
      rw [backZero] at emitted
      have value : U (j + 1) = P (j + 1) + 1 := by
        simpa only [Nat.add_zero, Nat.mod_self, Nat.mod_eq_of_lt lowSmall] using emitted
      exact Or.inl ⟨low,backZero,value⟩
    · have upper : P (j + 1) = 9 ∨ P (j + 1) = 10 := by omega
      rcases upper with pNine | pTenNext
      · have backSmall : carry P (W - (j + 1)) < 10 := by omega
        have delay : (10 + carry P (W - (j + 1))) % 10 =
            carry P (W - (j + 1)) := by
          simp only [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt backSmall]
        have emitted := emitP
        rw [pNine,delay] at emitted
        exact Or.inr (Or.inl ⟨pNine,by omega⟩)
      · have high := pHigh
        rw [pTenNext] at high
        have backOne : carry P (W - (j + 1)) = 1 := by omega
        have emitted := emitP
        rw [pTenNext,backOne] at emitted
        exact Or.inr (Or.inr ⟨pTenNext,by omega⟩)
  have uBound : U (j + 1) ≤ 9 := by
    rcases pNextCases with low | nine | ten
    · omega
    · omega
    · omega
'''
old_eight='    have pEight : P (j + 1) = 8 := by omega\n'
new_eight='''    have pEight : P (j + 1) = 8 := by
      rcases pNextCases with low | nine | ten
      · omega
      · omega
      · omega
'''
assert old.count(anchor)==old.count(old_eight)==1
new=old.replace(anchor,cases,1).replace(old_eight,new_eight,1)
assert new.count(cases)==new.count(new_eight)==1
assert new.replace(cases,anchor,1).replace(new_eight,old_eight,1)==old
def headers(text):
 out={}
 for m in re.finditer(r'(?m)^(?:private )?theorem ([A-Za-z0-9_]+)',text):
  end=text.index(':=',m.start());out[m.group(1)]=text[m.start():end]
 return out
assert headers(new)==headers(old)
P.mkdir(parents=True,exist_ok=True)
(P/'LowerFirstExitCarryPorts.lean').write_text(new)
(P/'LowerFirstExitCarryPortsAudit.lean').write_text(audit)
(P/'reference').mkdir(exist_ok=True)
(P/'reference/FAILED_SOURCE.lean').write_text(old)
delta={'schema':1,'status':'SOURCE_ONLY_PROOF_TERM_CORRECTION','baseline_source':pin(old),'corrected_source':pin(new),'unchanged_literal_audit':pin(audit),
 'operations':[{'before':anchor,'after':cases,'occurrences':1},{'before':old_eight,'after':new_eight,'occurrences':1}],
 'whole_inverse_exact':True,'all_public_and_private_headers_exact':True,'headers':headers(new),
 'changed_declaration':'same_lower_zero_exit_next_profile','failed_lines':[287,313],
 'mathematical_change':'No statement change. Make the SAME predecessor emission split explicit at Pnext<=8, Pnext9, Pnext10; normalize its delayed digit before the two scalar conclusions.',
 'public_premise_changes':0,'new_public_declarations':0,'audit_changes':0,'native_executions':0}
(P/'SOURCE_CORRECTION.json').write_text(json.dumps(delta,indent=2)+'\n')
print(json.dumps({'source':pin(new),'audit':pin(audit),'inverse_operations':2,'exact_headers':len(headers(new)),'native_executions':0}))
