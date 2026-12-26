from pathlib import Path
import hashlib,json
B=Path(__file__).resolve().parent
original=(B/'IncomingEleventh.original-r1.lean.txt').read_text()
helper='''private theorem five_predecessor_split
    (f8 b8 b9 o9 : Nat)
    (hf8 : f8 = 6 ∨ f8 = 15) (hb9 : b9 ≤ 1)
    (hb8 : b8 = (f8+b9)/10)
    (hid : 5+10*b8 = o9+f8+b9) :
    f8 = 15 ∧ o9 = 0 ∧ b9 = 0 := by
  rcases hf8 with hsix | hfifteen
  · have hzero : b8 = 0 := by omega
    omega
  · have hone : b8 = 1 := by omega
    exact ⟨hfifteen,by omega,by omega⟩

'''
old='''      have f8Fifteen : f 8 = 15 := by
        rcases hf8 with hsix | hfifteen
        · omega
        · exact hfifteen
      have fLow9One : carry f 9 = 1 := by omega
      have fOut9Zero : output f 9 = 0 := by omega
      have fBack9Zero : carry f (F-9) = 0 := by omega
'''
new='''      have hfiveBalance : 5 + 10 * carry f (F-8) =
          output f 9 + f 8 + carry f (F-9) := by
        simpa only [hfive] using fToA9
      obtain ⟨f8Fifteen,fOut9Zero,fBack9Zero⟩ :=
        five_predecessor_split (f 8) (carry f (F-8)) (carry f (F-9))
          (output f 9) hf8 fBack9Bound fBack8 hfiveBalance
      have fLow9One : carry f 9 = 1 := by omega
'''
assert original.count(old)==1
repaired=original.replace('private theorem eleventh_from_tenth',helper+'private theorem eleventh_from_tenth',1).replace(old,new)
assert repaired.replace(helper,'',1).replace(new,old)==original
(B/'IncomingEleventh.r2.lean.txt').write_text(repaired)
diag=repaired[:repaired.index('theorem physical_three_growths_eleventh')].replace('set_option maxHeartbeats 4000000','set_option maxHeartbeats 100000')+'\nend P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh\n'
(B/'work/P196/Direct196Nongrowth/IncomingEleventhPrivateR2Diagnostic.lean').write_text(diag)
report={'status':'SOURCE_REPAIR_DIAGNOSTIC_PENDING','repair':'One private four-scalar lemma; replace only the five-branch extraction with its exact invocation. All original declarations and full audit retained.','source_bytes':len(repaired.encode()),'source_sha256':hashlib.sha256(repaired.encode()).hexdigest(),'audit_bytes':len((B/'ImportedAudit.original-r1.lean.txt').read_bytes()),'audit_sha256':hashlib.sha256((B/'ImportedAudit.original-r1.lean.txt').read_bytes()).hexdigest(),'reverse_reconstruction_pass':True,'native_acceptance':False}
(B/'R2_PREPARATION.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
