from pathlib import Path
import json,hashlib,shutil
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneComplementaryThreeRows32'
s=P.joinpath(m+'.lean').read_text();audit=P.joinpath(m+'Audit.lean').read_bytes()
old=s[s.index('private theorem scalar_next_lower'):s.index('private theorem sixteen_high')]
new='''private theorem nine_zero_high (u a : Nat)
    (hu : 9≤u) (ha : a≤1) (hh : (u+a)/10=0) : u=9 ∧ a=0 := by omega

private theorem bit_cases (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by omega

private theorem scalar_next_lower (u t r q a b c : Nat)
    (hu : 9≤u) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (huHigh : (u+a)/10=0)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : 14≤q := by
  obtain ⟨rfl,rfl⟩ := nine_zero_high _ _ hu ha huHigh
  have tn : t=18 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using et
  subst t
  rcases bit_cases _ hb with rfl | rfl <;> rcases bit_cases _ hc with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at eq <;> omega

'''
assert s.count(old)==1
prefix=json.loads(P.joinpath('diagnostic_private_prefix/DIAGNOSTIC_RECEIPT.json').read_text());selection=json.loads(P.joinpath('diagnostic_selection_prefix/DIAGNOSTIC_RECEIPT.json').read_text())
assert prefix['timed_out'] and prefix['returncode']!=0 and selection['returncode']==0 and not selection['timed_out']
f=P/'failed_attempt2';f.mkdir()
for n in [m+'.lean',m+'Audit.lean','LEAN_VERIFICATION.json','compile.log','compile.resource.json','verify_three_stages.py','SOURCE_REPAIR_DELTA.json']:
 shutil.copy2(P/n,f/n)
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).unlink()
out=s.replace(old,new,1);assert out.replace(new,old,1)==s
assert out[out.index('theorem same_u26_one_complementary_three_rows32'):]==s[s.index('theorem same_u26_one_complementary_three_rows32'):]
P.joinpath(m+'.lean').write_text(out);assert P.joinpath(m+'Audit.lean').read_bytes()==audit
fp=lambda b:{'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
P.joinpath('SCALAR_CONTEXT_CORRECTION.json').write_text(json.dumps({'schema':1,'before':old,'after':new,'whole_before':fp(s.encode()),'whole_after':fp(out.encode()),'inverse_exact':True,'public_type_and_proof_unchanged':True,'literal_audit_unchanged':True,'evidence':'The full private prefix timed out; the exact selection prefix preceding scalar_next_lower completed. Isolated two-variable arithmetic and bit cases replace arithmetic over the complete quotient/modulo context. No claim is made about a specific internal omega instruction.','failed_attempts_preserved':['failed_attempt1','failed_attempt2'],'diagnostics_preserved':['diagnostic_private_prefix','diagnostic_selection_prefix']},indent=2)+'\n')
print(json.dumps({'source':fp(out.encode()),'change':'isolated private scalar arithmetic only'}))
