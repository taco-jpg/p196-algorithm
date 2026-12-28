from pathlib import Path
import shutil,json
r=Path(__file__).resolve().parent;h=r/'history/attempt6';h.mkdir(parents=True,exist_ok=False)
for n in ['UpperTenRefinements.lean','UpperTenRefinementsAudit.lean','compile.log','LEAN_VERIFICATION.json','verify_three_stages.py','SCALARS.lean.txt','GENERIC_PROOF.lean.txt','DECLARATION_PROGRESS.txt','FILE_PROGRESS_DIAGNOSTIC.json']:
 shutil.copyfile(r/n,h/n)
p=r/'SCALARS.lean.txt';s=p.read_text();start=s.index('private theorem upper_high_next_scalar');end=s.index('private theorem upper_five_row_bounds',start);old=s[start:end];header=old.split(' := by',1)[0]
helpers='''private theorem nine_reflected_bit (k b : Nat) (hb : b ≤ 1) (hk : k = (9 + b) / 10) : b = k := by omega

private theorem exact_bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by omega

'''
body=''' := by
  have aOne : a = 1 := by
    clear hu hx hy hd ha hb hc hv hw hz
    rcases rows with h | h | h | h | h | h <;> omega
  have uNine : u = 9 := by
    clear rows hqh hy hd hb hc hv hw hz
    omega
  have xOne : x = 1 := by
    clear rows hqh hy hd hb hc hv hw hz
    omega
  subst u x
  simp only [Nat.reduceAdd,Nat.reduceMod] at hv
  subst v
  have current : (q = 9 ∧ b = 0 ∧ c = 0) ∨ (q = 10 ∧ b = 0 ∧ c = 1) ∨
      (q = 11 ∧ b = 1 ∧ c = 0) := by
    clear hu hx hy hd ha hb hc hw hz aOne
    rcases rows with h | h | h | h | h | h <;> omega
  have yEq : y = b := nine_reflected_bit b y hy hb
  rcases current with ⟨q9,b0,c0⟩ | ⟨q10,b0,c1⟩ | ⟨q11,b1,_c0⟩
  · have y0 : y = 0 := yEq.trans b0
    have w9 : w = 9 := by simpa only [y0,Nat.reduceAdd,Nat.reduceMod] using hw
    have dEq : d = c := nine_reflected_bit c d hd (by simpa only [w9] using hc)
    have d0 : d = 0 := dEq.trans c0
    have z18 : z = 18 := by simpa only [w9,d0,Nat.reduceAdd,Nat.reduceMod] using hz
    exact ⟨rfl,rfl,Or.inl ⟨q9,rfl,w9,z18,rfl,y0,d0⟩⟩
  · have y0 : y = 0 := yEq.trans b0
    have w9 : w = 9 := by simpa only [y0,Nat.reduceAdd,Nat.reduceMod] using hw
    have dEq : d = c := nine_reflected_bit c d hd (by simpa only [w9] using hc)
    have d1 : d = 1 := dEq.trans c1
    have z9 : z = 9 := by simpa only [w9,d1,Nat.reduceAdd,Nat.reduceMod] using hz
    exact ⟨rfl,rfl,Or.inr (Or.inl ⟨q10,rfl,w9,z9,rfl,y0,d1⟩)⟩
  · have y1 : y = 1 := yEq.trans b1
    have w0 : w = 0 := by simpa only [y1,Nat.reduceAdd,Nat.reduceMod] using hw
    have zEq : z = d := by
      simpa only [w0,Nat.zero_mod,Nat.zero_add,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hd (by decide : 1 < 10))] using hz
    have zCases : z = 0 ∨ z = 1 := by
      rcases exact_bit_cases d hd with d0 | d1
      · exact Or.inl (zEq.trans d0)
      · exact Or.inr (zEq.trans d1)
    exact ⟨rfl,rfl,Or.inr (Or.inr ⟨q11,rfl,w0,zCases,rfl,y1,zEq.symm⟩)⟩

'''
new=helpers+header+body;s=s[:start]+new+s[end:];p.write_text(s)
(r/'HIGH_PROFILE_SIMPLIFIER_REPAIR.json').write_text(json.dumps({'schema':1,'before':old,'after':new,'failure':'Actual attempt6 compiler recursion-depth errors at the broad simp_all in upper_high_next_scalar; failed sorryAx output not accepted.','correction':'Replace that private body with three explicit current-row/carry calculations and two bounded private Nat helpers. No recursion/resource increase or public type/audit change. Compile-only relative progress file writes are removed from the final source.'},indent=2)+'\n')
for n in ['compile.log','LEAN_VERIFICATION.json']:(r/n).unlink()
