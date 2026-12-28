from pathlib import Path
import json, shutil, hashlib

p=Path(__file__).resolve().parent
module='SeventeenOneU26OneQ28TwoExclusion'
src=p/(module+'.lean')
old=src.read_text()
audit=(p/(module+'Audit.lean')).read_bytes()
history=p/'failed_attempt2'
history.mkdir()
for name in [module+'.lean',module+'Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','SOURCE_REPAIR_DELTA.json']:
    shutil.copy2(p/name,history/name)
prior=json.loads((p/'SOURCE_REPAIR_DELTA.json').read_text())
s=old
ops=[]
def change(before,after,label):
    global s
    assert s.count(before)==1,(label,s.count(before))
    s=s.replace(before,after,1)
    ops.append({'label':label,'before':before,'after':after})

change('import SeventeenOneU26OneQ28TwoFuture30\n','import SeventeenOneU26OneQ28TwoFuture30\nimport SeventeenOneU26OneQ28TwoFutureUpper30\n','add exact checked upper-bound supplier')
change('open P196.Research.SeventeenOneU26OneQ28TwoFuture30\n','open P196.Research.SeventeenOneU26OneQ28TwoFuture30\nopen P196.Research.SeventeenOneU26OneQ28TwoFutureUpper30\n','open checked supplier namespace')
change('  (u = 3 ∧ t = 7 ∧ r = 14 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨\n  (u = 4 ∧ t = 9 ∧ r = 18 ∧ a = 0 ∧ b = 0 ∧ c = 0)',
       '  (u = 3 ∧ t = 7 ∧ r = 14 ∧ q = 8 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨\n  (u = 3 ∧ t = 7 ∧ r = 14 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨\n  (u = 4 ∧ t = 9 ∧ r = 18 ∧ a = 0 ∧ b = 0)',
       'retain both actual reflected-R-one rows omitted in the failed private selector')
change('  rcases h with h | h | h | h <;> omega','  rcases h with h | h | h | h | h <;> omega','five-case bound selector')

helpers='''private theorem finite_AP30_lower : ∀ (x y : Fin 19) (a b c : Fin 2),
    b.val = (nextP30 x.val y.val a.val + c.val) / 10 →
    (nextU29 x.val y.val a.val b.val = 3 ∨ nextU29 x.val y.val a.val b.val = 4) →
      nextU29 x.val y.val a.val b.val + 1 ≤ nextU30 x.val y.val a.val b.val := by
  decide

private theorem same_ancestor_ten_next_lower (x y a b c u v : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (he : b = (nextP30 x y a + c) / 10)
    (hu : u = nextU29 x y a b) (hv : v = nextU30 x y a b) :
    (u = 3 ∨ u = 4) → u + 1 ≤ v := by
  have h := finite_AP30_lower ⟨x,Nat.lt_succ_of_le hx⟩ ⟨y,Nat.lt_succ_of_le hy⟩
    ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ he
  simpa only [← hu,← hv] using h

private theorem two_zero_back_small (u t a b : Nat)
    (hu : (u + a) / 10 = 0) (ht : (t + b) / 10 = 0)
    (et : t = u % 10 + (u + a) % 10) : u ≤ 4 := by
  have h0 : u < 10 := by omega
  have h1 : u + a < 10 := by omega
  rw [Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] at et
  omega

private theorem four_high_q30 (t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (ht : (t + b) / 10 = 0)
    (et : t = 4 % 10 + (4 + a) % 10)
    (er : r = t % 10 + (t + b) % 10)
    (eq : q = (r + 1) % 10 + (r + c) % 10) : 13 ≤ q := by
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    subst a b c <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;> omega

'''
start=old.index('theorem same_ten_ancestor_port30 ')
end=old.index('\ntheorem same_u26_one_nine27_q28_two_excluded',start)
port=old[start:end].rstrip()+'\n\n'
lower=port.replace('theorem same_ten_ancestor_port30 ','private theorem same_ten_ancestor_lower_port30 ',1)
lower=lower.replace('    31 ≤ V ∧ ((U 29 = 1 ∨ U 29 = 2) → U 30 ≤ 12) ∧\n      ((U 29 = 3 ∨ U 29 = 4) → 3 ≤ U 30) := by',
                    '    (U 29 = 3 ∨ U 29 = 4) → U 29 + 1 ≤ U 30 := by',1)
lower=lower.replace('have hp := same_ancestor_ten_next_port','have hp := same_ancestor_ten_next_lower',1)
lower=lower.replace('  exact ⟨hV31,hp⟩','  exact hp',1)
assert lower != port and 'same_ancestor_ten_next_lower' in lower
change('\ntheorem same_u26_one_nine27_q28_two_excluded','\n'+helpers+lower+'theorem same_u26_one_nine27_q28_two_excluded','add stronger private SAME-ancestor port and two narrow arithmetic facts')
change('  have hL31 : 31 ≤ L :=',
       '  have hLowerPort := same_ten_ancestor_lower_port30 A P U V W hA hP hV30 hWV\n    hGrowA hGrowP hAP hPU hA0 hA28 hAl29 hP28 hPl29 hU29pos\n  have hL31 : 31 ≤ L :=','use stronger actual SAME-history lower port')
change('  have hRows27 := same_u26_one_forward27',
       '  have hTwoSmall (hu : carry U (L - 30) = 0) (ht : carry (T U L) (L - 30) = 0) : U 30 ≤ 4 :=\n    two_zero_back_small _ _ _ _ (hu30.symm.trans hu) (ht30.symm.trans ht) et30\n  have hRows27 := same_u26_one_forward27','derive two-reflected-zero upper bound')
change('  rcases hRows with h | h | h | h\n','  rcases hRows with h | h | h | h | h\n','five actual row cases')
before='''  · obtain ⟨u29,_,_,uh,th,rh⟩ := h
    exact (Nat.not_succ_le_self 2) (Nat.le_trans (hPort.2 (Or.inl u29)) (hSmall uh th rh))
  · obtain ⟨u29,_,_,uh,th,rh⟩ := h
    exact (Nat.not_succ_le_self 2) (Nat.le_trans (hPort.2 (Or.inr u29)) (hSmall uh th rh))'''
after='''  · obtain ⟨u29,_,_,_,uh,th,rh⟩ := h
    exact (Nat.not_succ_le_self 2) (Nat.le_trans (hPort.2 (Or.inl u29)) (hSmall uh th rh))
  · obtain ⟨u29,_,r29,q29,uh,th,_⟩ := h
    have lo : 4 ≤ U 30 := by simpa only [u29] using hLowerPort (Or.inl u29)
    have u30 : U 30 = 4 := Nat.le_antisymm (hTwoSmall uh th) lo
    have eq30 : Q U L 30 = (R U L 30 + 1) % 10 + (R U L 30 + carry (R U L) (L - 31)) % 10 := by
      simpa only [Q,rl30,r29] using row_ng (R U L) L 30 hR h30L hcR
    have qLower : 13 ≤ Q U L 30 := four_high_q30 _ _ _ _ _ _ ub31 tb31 rb31
      (ht30.symm.trans th) (by simpa only [u30] using et30) er30 eq30
    have qUpper := future_sixteen_two_nine_upper30 (Q U L) L hQ hB hL31 hcQ hcB hcC hsmall
      hQ27 hQ28 q29 ql28 bl28 cl28
    exact (Nat.not_succ_le_self 12) (Nat.le_trans qLower qUpper)
  · obtain ⟨u29,_,_,uh,th⟩ := h
    have lo : 5 ≤ U 30 := by simpa only [u29] using hLowerPort (Or.inr u29)
    exact (Nat.not_succ_le_self 4) (Nat.le_trans lo (hTwoSmall uh th))'''
change(before,after,'complete the two missing reflected-one cases without weakening public statement')

def headers(t):
    import re
    return [m.group(0).split(':=',1)[0] for m in re.finditer(r'^theorem [\s\S]*?:=',t,re.M)]
assert headers(s)==headers(old)
inv=s
for o in reversed(ops):
    assert inv.count(o['after'])==1
    inv=inv.replace(o['after'],o['before'],1)
assert inv==old
assert (p/(module+'Audit.lean')).read_bytes()==audit
src.write_text(s)
(p/'SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'prior_repair':prior,'second_repair':ops,'qualification':'Two omitted private reflected-R-one cases were exposed by failed compilation. Both public statements and the imported literal audit remain byte-identical. No successful stage was rerun.'},indent=2)+'\n')
for name in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:
    (p/name).unlink()
runner=p/'verify_three_stages.py'
r=runner.read_text()
r=r.replace("for path, expected in dependency_objects.items():", "dependency_objects['/workspace/scratch/audit-seventeen-one-u26-one-q28-two-future-upper30-0001/SeventeenOneU26OneQ28TwoFutureUpper30.olean'] = 'b825f5f15392053953ad497f6c9df2aaa959d13f042dd786bf1013995d361a0a'\nfor path, expected in dependency_objects.items():",1)
r=r.replace("[str(root),", "[str(root),'/workspace/scratch/audit-seventeen-one-u26-one-q28-two-future-upper30-0001',",1)
runner.write_text(r)
print(json.dumps({'source_bytes':len(s.encode()),'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'operations':len(ops),'public_headers_unchanged':True,'audit_unchanged':True,'failed_attempt2_preserved':True,'dependencies':19}))
