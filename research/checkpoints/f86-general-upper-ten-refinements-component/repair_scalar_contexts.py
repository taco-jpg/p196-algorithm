from pathlib import Path
import json,shutil
r=Path(__file__).resolve().parent;h=r/'history/attempt5';h.mkdir(parents=True,exist_ok=False)
for n in ['UpperTenRefinements.lean','UpperTenRefinementsAudit.lean','compile.log','LEAN_VERIFICATION.json','verify_three_stages.py','BOUNDED_HEARTBEAT_DIAGNOSTIC.json','SCALARS.lean.txt','GENERIC_PROOF.lean.txt']:
 shutil.copyfile(r/n,h/n)
p=r/'SCALARS.lean.txt';s=p.read_text();a='  have aOne : a = 1 := by rcases rows with h | h | h | h | h | h <;> omega\n  have uNine : u = 9 := by omega\n  have xOne : x = 1 := by omega';b='''  have aOne : a = 1 := by
    clear hu hx hy hd ha hb hc hv hw hz
    rcases rows with h | h | h | h | h | h <;> omega
  have uNine : u = 9 := by
    clear rows hqh hy hd hb hc hv hw hz
    omega
  have xOne : x = 1 := by
    clear rows hqh hy hd hb hc hv hw hz
    omega''';assert s.count(a)==1;s=s.replace(a,b)
added='''
private theorem upper_five_row_bounds (t r q a b c : Nat) (rows : UpperFiveRows t r q a b c) :
    11 ≤ t ∧ t ≤ 12 ∧ r ≤ 5 := by
  rcases rows with h | h | h | h | h | h <;> omega

private theorem upper_five_div_t (t : Nat) (hlo : 11 ≤ t) (hhi : t ≤ 12) : t / 10 = 1 := by omega

private theorem upper_five_div_r (r : Nat) (hhi : r ≤ 5) : (r + 1) / 10 = 0 := by omega

private theorem upper_five_zero_cuts (t r q a b c : Nat) (rows : UpperFiveRows t r q a b c)
    (cuts : a = 0 ∧ b = 0 ∧ c = 0) :
    t = 11 ∧ r = 2 ∧ q = 5 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases rows with h | h | h | h | h | h <;> omega
'''
s+=added;p.write_text(s)
p=r/'GENERIC_PROOF.lean.txt';s=p.read_text();ops=[
('  have tBounds : 11 ≤ T U L i ∧ T U L i ≤ 12 := by\n    rcases rows with h | h | h | h | h | h <;> omega\n  have rBounds : R U L i ≤ 5 := by rcases rows with h | h | h | h | h | h <;> omega','  have bounds := upper_five_row_bounds (T U L i) (R U L i) (Q U L i)\n    (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1))) rows'),
('    rw [row_low (T U L) i,hTl,Nat.add_zero]\n    omega','    rw [row_low (T U L) i,hTl,Nat.add_zero]\n    exact upper_five_div_t (T U L i) bounds.1 bounds.2.1'),
('    rw [row_low (R U L) i,hRl]\n    omega','    rw [row_low (R U L) i,hRl]\n    exact upper_five_div_r (R U L i) bounds.2.2'),
('    rcases rows with h | h | h | h | h | h <;> omega\n  · intro qHigh','    exact upper_five_zero_cuts (T U L i) (R U L i) (Q U L i)\n      (carry U (L - (i + 1))) (carry (T U L) (L - (i + 1))) (carry (R U L) (L - (i + 1))) rows cuts\n  · intro qHigh'),
('(by omega) hcU','(Nat.lt_of_succ_lt hi) hcU'),('(by omega) hcT','(Nat.lt_of_succ_lt hi) hcT'),('(by omega) hcR','(Nat.lt_of_succ_lt hi) hcR')]
for before,after in ops:assert s.count(before)==1,(before,s.count(before));s=s.replace(before,after)
p.write_text(s)
(r/'SCALAR_CONTEXT_REPAIR.json').write_text(json.dumps({'schema':1,'scalar_operation':{'before':a,'after':b},'added_private_helpers':added,'generic_operations':[{'before':a,'after':b}for a,b in ops],'qualification':'Bounded row consequences are moved into private scalar contexts and irrelevant equations cleared before three omega calls; no public premise/type/audit change. Restore the original8000000 heartbeat ceiling for the actual proof.'},indent=2)+'\n')
for n in ['compile.log','LEAN_VERIFICATION.json']:(r/n).unlink()
