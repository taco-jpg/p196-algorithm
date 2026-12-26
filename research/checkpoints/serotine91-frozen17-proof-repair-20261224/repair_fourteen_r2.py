from pathlib import Path
import hashlib,json,difflib,re
B=Path(__file__).resolve().parent
short='ElevenSixFourteenIncomingFiveFourNineFourteen'
source=B/'work/P196/Direct196Nongrowth'/f'{short}.lean'
old=source.read_text()
sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
assert sha(old)=='be3669d817f4e6ea9aabbcf3383881d83eb5532510bbbc3eb86dbf8a1c82d17b'
replacements=[
('''        · have hZTen : z=10 := by omega
          have hRLOne : rl=1 := by omega
          omega''','''        · have hZTen : z=10 := by omega
          have hRLOne : rl=1 := by omega
          exfalso
          omega'''),
('''        have hZBounds : 11 ≤ z ∧ z ≤ 12 := by omega
        have hRLOne : rl=1 := by omega
        omega''','''        have hZBounds : 11 ≤ z ∧ z ≤ 12 := by omega
        have hRLOne : rl=1 := by omega
        exfalso
        omega'''),
('''            hQ,hEtaOne,hThetaZero,hULOne,hTLZero,hRLOne⟩)))
        · omega''','''            hQ,hEtaOne,hThetaZero,hULOne,hTLZero,hRLOne⟩)))
        · exfalso
          omega'''),
('''    change (u 14+carry u 14)/10=u 14/10
    rw [hULow]''','''    change (u 14+carry u 14)/10=u 14/10
    rw [hULow,Nat.add_zero]'''),
('''    change (R 14+carry R 14)/10=R 14/10
    rw [hRL]''','''    change (R 14+carry R 14)/10=R 14/10
    rw [hRL,Nat.add_zero]''')]
new=old
for a,b in replacements:
 assert new.count(a)==1,a
 new=new.replace(a,b)
headers=lambda s:re.findall(r'(?ms)^(?:private )?theorem .*? := by',s)
assert headers(old)==headers(new)
assert not re.search(r'\b(sorry|admit|axiom)\b',new)
D=B/'repairs'/f'{short}R2';D.mkdir(exist_ok=False)
original=(B/'repairs'/f'{short}R1'/'original.lean.txt').read_text()
(D/'original.lean.txt').write_text(original)
(D/'r1.lean.txt').write_text(old)
(D/'repaired.lean.txt').write_text(new)
for name,a,b in [('SOURCE.diff',original,new),('R1_TO_R2.diff',old,new)]:
 (D/name).write_text(''.join(difflib.unified_diff(a.splitlines(True),b.splitlines(True),fromfile='before',tofile='after')))
rec={'module':'P196.Direct196Nongrowth.'+short,'status':'SOURCE_REPAIR_PENDING_NATIVE_DIAGNOSTIC','original_sha256':sha(original),'r1_sha256':sha(old),'source_sha256':sha(new),'source_bytes':len(new.encode()),'public_and_private_headers_identical':True,'audit_unchanged':True,'edits':['Three contradictory scalar branches now target False before omega, avoiding expansion of the large disjunctive conclusion.','Two actual carry equalities explicitly simplify addition by zero.'],'evidence':'fourteen_diagnostic/low-heartbeat.log','prior_full_failure':'exit -9, empty log, no object; cause unlocalized','prior_probe_failure':'200000 heartbeat limit localizes expensive branches and unsolved add-zero goals; no object requested'}
(D/'REPAIR.json').write_text(json.dumps(rec,indent=2)+'\n')
source.write_text(new)
print(json.dumps(rec,indent=2))
