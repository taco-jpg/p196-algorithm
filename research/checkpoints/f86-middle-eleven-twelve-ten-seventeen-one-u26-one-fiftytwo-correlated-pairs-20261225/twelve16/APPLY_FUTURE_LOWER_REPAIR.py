from pathlib import Path
import shutil,json,hashlib
P=Path(__file__).resolve().parent
provider=Path('/workspace/scratch/audit-seventeen-one-u26-one-nine-two-future-lower30-0001')
rpt=json.loads((provider/'LEAN_VERIFICATION.json').read_text());assert rpt['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
D=P/'failed_attempt1';D.mkdir(exist_ok=False)
for n in ['SeventeenOneU26OneTwelve28SixteenRows29.lean','SeventeenOneU26OneTwelve28SixteenRows29Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json']:shutil.copy2(P/n,D/n)
s=(P/'SeventeenOneU26OneTwelve28SixteenRows29.lean').read_text();a=s.index('private theorem one_zero_one_nine');b=s.index('private theorem three_zero_eighteen',a)
old=s[a:b]
new='''private theorem one_zero_one_small (u t r q a b c : Nat)
    (hUpper : u≤12) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hu : (u+a)/10=1) (ht : (t+b)/10=0) (hr : (r+c)/10=1)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : q≤9 := by
  have hU : u=9 ∨ u=10 ∨ u=11 ∨ u=12 := by omega
  have hA : a=0 ∨ a=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  have hC : c=0 ∨ c=1 := by omega
  rcases hU with hU | hU | hU | hU <;> rcases hA with hA | hA <;>
    rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    subst u a b c <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at eq <;> subst q <;> omega

'''
ops=[(old,new),('import SeventeenOneU26OneFourFutureTails30\n','import SeventeenOneU26OneFourFutureTails30\nimport SeventeenOneU26OneNineTwoFutureLower30\n'),('open P196.Research.SeventeenOneU26OneFourFutureTails30\n','open P196.Research.SeventeenOneU26OneFourFutureTails30\nopen P196.Research.SeventeenOneU26OneNineTwoFutureLower30\n'),('''    (hFour : u=4 → v≤12) (hSix : u=6 → 4≤v) (hNine : u=9 → 7≤v)''','''    (hFour : u=4 → v≤12) (hSix : u=6 → 4≤v) (hNine : u=9 → 7≤v)
    (hNextLarge : q0=9 → q=2 → 10≤qq)'''),('''            have hQ := one_zero_one_nine v tt rr qq x y z hUpper hx hy hz hu.symm ht.symm hr.symm et er eq
            exact False.elim (hBad (Or.inr (Or.inl ⟨rfl,rfl,hQ⟩))))''','''            have hQ := one_zero_one_small v tt rr qq x y z hUpper hx hy hz hu.symm ht.symm hr.symm et er eq
            have hLarge := hNextLarge rfl rfl
            exact False.elim (by omega))'''),('''  exact select_twelve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCandidates''','''  have hNextLarge := future_sixteen_nine_two_lower30 (Q U L) L hQ hB
    (Nat.le_trans (by decide : 31≤32) hL32) hcQ hcB hcC hsmall hQ27 ql28 bl28 cl28
  exact select_twelve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCandidates'''),('''    ub31 tb31 rb31 rn29 hu30 ht30 hr30 et30 er30 eq30 hBad''','''    hNextLarge ub31 tb31 rb31 rn29 hu30 ht30 hr30 et30 er30 eq30 hBad''')]
t=s
for a,b in ops:assert t.count(a)==1,(a[:80],t.count(a));t=t.replace(a,b)
back=t
for a,b in reversed(ops):assert back.count(b)==1;back=back.replace(b,a)
assert back==s
(P/'SeventeenOneU26OneTwelve28SixteenRows29.lean').write_text(t)
r=(P/'verify_three_stages.py').read_text();line="dependency_objects['"+str(provider/ 'SeventeenOneU26OneNineTwoFutureLower30.olean')+"'] = '"+rpt['object']['sha256']+"'\n";ix=r.index('for path, expected in dependency_objects.items():');rr=r[:ix]+line+r[ix:]
ra="env['LEAN_PATH'] = os.pathsep.join([str(root),";rb=ra+repr(str(provider))+',';assert rr.count(ra)==1;rr=rr.replace(ra,rb);(P/'verify_three_stages.py').write_text(rr)
(P/'SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'failed_compile_seconds':16.088186533001135,'cause':'The attempted private high101 scalar conclusion q=9 omitted the valid u=12 alternatives q=0..5. The corrected private conclusion q<=9 retains them. A distinct checked actual-future theorem proves q30>=10 for q28=9,q29=2, excluding the entire retained range without strengthening any public premise.','operations':[{'before':a,'after':b}for a,b in ops],'runner_operations':[{'insert_before':'for path, expected in dependency_objects.items():','text':line},{'before':ra,'after':rb}],'before_source_sha256':hashlib.sha256(s.encode()).hexdigest(),'after_source_sha256':hashlib.sha256(t.encode()).hexdigest(),'public_type_and_literal_audit_unchanged':True,'new_public_premises':0,'native_successful_stage_repetitions':0},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).unlink()
print('Preserved failed overstrong private conclusion; exact broader scalar plus checked actual future lower bound.')
