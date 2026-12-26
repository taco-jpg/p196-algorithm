from pathlib import Path
import json,hashlib
B=Path(__file__).resolve().parent
original=(B/'IncomingEleventh.r2.lean.txt').read_text()
helper='''private theorem paired_incoming_upper
    (v o c a b : Nat) (ho : o ≤ 9) (hc : c ≤ 1)
    (hid : v + 10*b = o+a+c)
    (hab : (a=14 ∧ b=1) ∨ (a=5 ∧ b=0)) : v ≤ 15 := by
  rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega

'''
start=original.index('  have e10Upper : e 10 ≤ 15 := by')
end=original.index('  have eToU10 :=',start)
old=original[start:end]
new='''  have e10Upper : e 10 ≤ 15 := by
    apply paired_incoming_upper (e 10) (output a 10) (carry a (A-10))
      (a 9) (carry a (A-9)) aOut10Bound aBack10Bound aToE10
    rcases hbranches with hA | hB
    · obtain ⟨ha9,_,_,haBack9⟩ := hA
      exact Or.inl ⟨ha9,haBack9⟩
    · obtain ⟨ha9,_,_,_,_,_,_,_,haBack9⟩ := hB
      exact Or.inr ⟨ha9,haBack9⟩
'''
repaired=original[:start]+new+original[end:]
repaired=repaired.replace('private theorem eleventh_from_tenth',helper+'private theorem eleventh_from_tenth',1)
assert repaired.replace(helper,'',1).replace(new,old)==original
(B/'IncomingEleventh.r3.lean.txt').write_text(repaired)
diag=repaired[:repaired.index('theorem physical_three_growths_eleventh')].replace('set_option maxHeartbeats 4000000','set_option maxHeartbeats 100000')+'\nend P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh\n'
(B/'work/P196/Direct196Nongrowth/IncomingEleventhPrivateR3Diagnostic.lean').write_text(diag)
receipt={'status':'SOURCE_REPAIR_DIAGNOSTIC_PENDING','repair':'Replace e10 upper-bound branch analysis by paired_incoming_upper using only original output bound, original reflected carry bound, exact growth identity and retained (a9,back9) alternatives. No public hypothesis or conclusion changes.','source_bytes':len(repaired.encode()),'source_sha256':hashlib.sha256(repaired.encode()).hexdigest(),'audit_sha256':hashlib.sha256((B/'ImportedAudit.original-r1.lean.txt').read_bytes()).hexdigest(),'reverse_reconstruction_pass':True,'native_acceptance':False}
(B/'R3_PREPARATION.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
