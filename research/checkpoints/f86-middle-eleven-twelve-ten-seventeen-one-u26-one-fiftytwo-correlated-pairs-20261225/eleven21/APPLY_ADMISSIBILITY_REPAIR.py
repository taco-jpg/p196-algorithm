from pathlib import Path
import shutil,json,hashlib
P=Path(__file__).resolve().parent;D=P/'failed_attempt2';D.mkdir(exist_ok=False)
for n in ['SeventeenOneU26OneEleven28TwentyOneRows29.lean','SeventeenOneU26OneEleven28TwentyOneRows29Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json']:shutil.copy2(P/n,D/n)
s=(P/'SeventeenOneU26OneEleven28TwentyOneRows29.lean').read_text();ops=[
('''    (ha : a ≤ 1) (hu : (u + a) / 10 = 1) (ht : (t + b) / 10 = 0)''','''    (huBound : u ≤ 18) (ha : a ≤ 1) (hu : (u + a) / 10 = 1) (ht : (t + b) / 10 = 0)'''),
('''  have hs : u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 := by omega''','''  have hs : u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by omega'''),
('''  rcases hs with hs | hs | hs | hs | hs <;> rcases hA with hA | hA <;>''','''  rcases hs with hs | hs | hs | hs <;> rcases hA with hA | hA <;>'''),
('''    (hTen : u = 10 → 15 ≤ v)
    (hx : x ≤ 1)''','''    (hTen : u = 10 → 15 ≤ v) (hVMax : v ≤ 18)
    (hx : x ≤ 1)'''),
('''one_low_tzero_upper v tt x y hx hu.symm ht.symm et''','''one_low_tzero_upper v tt x y hVMax hx hu.symm ht.symm et'''),
('''    ub31 tb31 rb31 hu30 ht30 hr30 et30 er30''','''    (hU.2.2.1 30 h30L) ub31 tb31 rb31 hu30 ht30 hr30 et30 er30''')]
t=s
for a,b in ops:assert t.count(a)==1,(a,t.count(a));t=t.replace(a,b)
back=t
for a,b in reversed(ops):assert back.count(b)==1;back=back.replace(b,a)
assert back==s
(P/'SeventeenOneU26OneEleven28TwentyOneRows29.lean').write_text(t)
(P/'ADMISSIBILITY_REPAIR.json').write_text(json.dumps({'schema':1,'observed_failure_seconds':14.600138344001607,'cause':'The private scalar helper omitted the actual admissible u<=18 bound. Its proposed unrestricted conclusion has the countercondition u=19,a=0,t=9,b=0. The original actual theorem already supplies u<=18.','operations':[{'before':a,'after':b}for a,b in ops],'before_sha256':hashlib.sha256(s.encode()).hexdigest(),'after_sha256':hashlib.sha256(t.encode()).hexdigest(),'public_type_unchanged':True,'literal_audit_unchanged':True,'no_new_public_premise':True,'native_successful_stage_repetitions':0},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).unlink()
print('Retained actual admissibility through private scalar selector; public statement unchanged.')
