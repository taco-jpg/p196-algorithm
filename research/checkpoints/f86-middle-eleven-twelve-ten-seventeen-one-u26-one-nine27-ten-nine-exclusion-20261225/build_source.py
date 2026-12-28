import ast,json,pathlib
P=pathlib.Path(__file__).resolve().parent
old=pathlib.Path('/workspace/scratch/audit-seventeen-one-u26-one-nine27-transitions-0001')
M='SeventeenOneU26OneNine27TenNineExclusion'
s=(old/'SeventeenOneU26OneNine27Transitions2829.lean').read_text()
copies=s[s.index('private theorem row_bit'):s.index('private theorem small_bit_div')]
copies=copies[:copies.index('private theorem row_ng')]+copies[copies.index('private theorem row_grow'):]
header=s[s.index('theorem same_u26_one_nine27_pairs28_29'):s.index(' :\n    30 ≤ V',s.index('theorem same_u26_one_nine27_pairs28_29'))]
header=header.replace('theorem same_u26_one_nine27_pairs28_29','theorem same_u26_one_nine27_ten_nine_excluded')
prefix='''import SeventeenOneU26OneNine27Transitions2829

namespace P196.Research.SeventeenOneU26OneNine27TenNineExclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneNine27Scalar2829
open P196.Research.SeventeenOneU26OneNine27Transitions2829
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''
small='''private theorem ten_mod_bit (b : Nat) (hb : b ≤ 1) :
    (10 + b) % 10 = b := by omega

private theorem emission_at_ten_bound (x b p : Nat) (hb : b ≤ 1)
    (he : p = (x + 1) % 10 + b) : p ≤ 10 := by
  have hm := Nat.mod_lt (x + 1) (by decide : 0 < 10)
  omega

private theorem nine_P_port (p a b : Nat) (hp : p ≤ 10) (ha : a ≤ 1) (hb : b ≤ 1)
    (he : 9 = p % 10 + a) (hh : a = (p + b) / 10) :
    p = 9 ∧ a = 0 ∧ b = 0 := by
  by_cases h : p < 10
  · rw [Nat.mod_eq_of_lt h] at he
    omega
  · have hp10 : p = 10 := by omega
    subst p
    omega

private theorem zero_cut_input (p u a b : Nat)
    (hp : (p + a) / 10 = 0) (hu : (u + b) / 10 = 0)
    (he : u = p % 10 + 9) : p = 0 := by
  have hsmall : p < 10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at he
  omega

private theorem A29_cases (x a b : Nat) (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (he : 9 = (x + 1) % 10 + a) (hh : a = (x + b) / 10) : x = 8 ∨ x = 17 := by
  by_cases h : x + 1 < 10
  · rw [Nat.mod_eq_of_lt h] at he
    omega
  · have hm : (x + 1) % 10 = x - 9 := by omega
    rw [hm] at he
    omega

private theorem nonzero_A_tail (x b z : Nat) (hx : x = 8 ∨ x = 17) (hb : b ≤ 1) :
    0 < z + (x + b) % 10 := by
  rcases hx with h | h <;> subst x <;> omega

private theorem table_ten_nine_cut (t r q a b c tt rr qq d e f : Nat)
    (h : ((10,t,r,q,a,b,c),(9,tt,rr,qq,d,e,f)) ∈ allowedPairs) : d = 0 := by
  simp [allowedPairs] at h
  omega

theorem same_ten_nine_ancestor_impossible
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hV : 30 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA28 : A 28 = 10) (hAl29 : carry A 29 = 1)
    (hP28 : P 28 = 0) (hPl29 : carry P 29 = 0)
    (hU29 : U 29 = 9) (hUh30 : carry U (L - 30) = 0) : False := by
  have h29V : 29 < V := Nat.lt_of_lt_of_le (by decide : 29 < 30) hV
  have h30W : 30 < W := by rw [hWV]; exact Nat.lt_succ_of_le hV
  have h29W : 29 < W := Nat.lt_trans (by decide : 29 < 30) h30W
  have h30L : 30 < L := by rw [hLW]; exact Nat.lt.step h30W
  have ah29b := row_bit A V (V - 29) hA (Nat.sub_le V 29)
  have ah30b := row_bit A V (V - 30) hA (Nat.sub_le V 30)
  have ph29b := row_bit P W (W - 29) hP (Nat.sub_le W 29)
  have ph30b := row_bit P W (W - 30) hP (Nat.sub_le W 30)
  have p29emit : P 29 = (A 29 + 1) % 10 + carry A (V - 29) := by
    have he := row_grow A V 28 hA h29V hGrowA
    rw [hAP 29 (Nat.lt.step h29V),hAl29,hA28,ten_mod_bit _ ah29b] at he
    exact he
  have p29bound := emission_at_ten_bound (A 29) (carry A (V - 29)) (P 29) ah29b p29emit
  have u29emit : 9 = P 29 % 10 + carry P (W - 29) := by
    have he := row_grow P W 28 hP h29W hGrowP
    have hm := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ph29b (by decide : 1 < 10))
    simpa only [hPU 29 (Nat.lt.step h29W),hU29,hPl29,hP28,Nat.add_zero,Nat.zero_add,hm] using he
  have ph29eq : carry P (W - 29) = (P 29 + carry P (W - 30)) / 10 :=
    row_high P W 29 hP h29W
  obtain ⟨p29,ph29,ph30⟩ := nine_P_port (P 29) (carry P (W - 29))
    (carry P (W - 30)) p29bound ph29b ph30b u29emit ph29eq
  have pl30 : carry P 30 = 0 := by rw [row_low P 29,p29,hPl29]
  have u30emit : U 30 = P 30 % 10 + 9 := by
    have he := row_grow P W 29 hP h30W hGrowP
    simpa only [hPU 30 (Nat.lt.step h30W),pl30,p29,ph30,Nat.add_zero] using he
  have ph30eq : (P 30 + carry P (W - 31)) / 10 = 0 := by
    have he := row_high P W 30 hP h30W
    rw [ph30] at he
    exact he.symm
  have uh30eq : (U 30 + carry U (L - 31)) / 10 = 0 := by
    have he := row_high U L 30 hU h30L
    rw [hUh30] at he
    exact he.symm
  have p30zero : P 30 = 0 := zero_cut_input (P 30) (U 30)
    (carry P (W - 31)) (carry U (L - 31)) ph30eq uh30eq u30emit
  have al0 : carry A 0 = 0 := rfl
  have al1 : carry A 1 = 0 := by rw [row_low A 0,hA0,al0]
  have p0 : P 0 = 10 := by
    have he := next_column_overflow_outer A V hA.1 hGrowA
    simpa only [hAP 0 (Nat.zero_lt_succ V),al1,hA0,Nat.mul_zero,Nat.add_zero] using he
  have hV31 : 31 ≤ V := by
    by_cases hEq : V = 30
    · have hs := hP.2.2.2.1 30 h30W
      rw [hWV,hEq] at hs
      have hp : P 30 = P 0 := by simpa using hs
      rw [p30zero,p0] at hp
      contradiction
    · omega
  have h30V : 30 < V := Nat.lt_of_lt_of_le (by decide : 30 < 31) hV31
  have ah29eq : carry A (V - 29) = (A 29 + carry A (V - 30)) / 10 :=
    row_high A V 29 hA h29V
  have a29cases : A 29 = 8 ∨ A 29 = 17 := A29_cases (A 29) (carry A (V - 29))
    (carry A (V - 30)) (hA.2.2.1 29 h29V) ah29b ah30b (by simpa only [p29] using p29emit) ah29eq
  have p30emit := row_grow A V 29 hA h30V hGrowA
  rw [hAP 30 (Nat.lt.step h30V),p30zero] at p30emit
  have hpos := nonzero_A_tail (A 29) (carry A (V - 30))
    ((A 30 + carry A 30) % 10) a29cases ah30b
  rw [← p30emit] at hpos
  exact Nat.lt_irrefl 0 hpos

'''
args='A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine'
body=''' :
    U 28 = 10 → U 29 ≠ 9 := by
  intro h28 h29
  obtain ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,_,hPairs⟩ :=
    same_u26_one_nine27_pairs28_29 '''+args+'''
  have hA28 : A 28 = 10 := hA28U.trans h28
  have hP28 : P 28 = 0 := Nat.add_right_cancel
    (show P 28 + 10 = 0 + 10 from hP28U.trans h28)
  rw [h28,h29] at hPairs
  have hUh30 := table_ten_nine_cut _ _ _ _ _ _ _ _ _ _ _ _ hPairs
  exact same_ten_nine_ancestor_impossible A P U V W L hA hP hU hV30 hWV hLW
    hGrowA hGrowP hAP hPU hA0 hA28 hAl29 hP28 hPl29 h29 hUh30

'''
end='''#print axioms same_ten_nine_ancestor_impossible
#print axioms same_u26_one_nine27_ten_nine_excluded
end P196.Research.SeventeenOneU26OneNine27TenNineExclusion
'''
source=prefix+copies+small+header+body+end
(P/(M+'.lean')).write_text(source)
audit='''import '''+M+'''
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneNine27TenNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''
for name in ['same_ten_nine_ancestor_impossible','same_u26_one_nine27_ten_nine_excluded']:
    i=source.index('theorem '+name); j=source.index(' := by',i)
    typ=source[i:j].replace('theorem '+name,'example',1)
    import re
    binders=re.findall(r'\(([A-Za-z][A-Za-z0-9_ ]*)\s*:',typ)
    names=[]
    for b in binders:names.extend(b.split())
    audit+=typ+' :=\n  '+name+' '+' '.join(names)+'\n\n'
audit+='#print axioms same_ten_nine_ancestor_impossible\n#print axioms same_u26_one_nine27_ten_nine_excluded\n'
(P/(M+'Audit.lean')).write_text(audit)
runner=(old/'verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneNine27Transitions2829'","module = '"+M+"'")
j=runner.index('dependency_objects = ')+len('dependency_objects = ');k=runner.index('\n',j)
deps=ast.literal_eval(runner[j:k]);deps[str(old/'SeventeenOneU26OneNine27Transitions2829.olean')]='fd2ddaf8c8988b638e31434030149b6826181b80413406222134e72b5d26a0a0'
runner=runner[:j]+repr(deps)+runner[k:]
runner=runner.replace("[str(root),","[str(root),'"+str(old)+"',",1)
runner=runner.replace('assert len(groups)==2','assert len(groups)==4')
(P/'verify_three_stages.py').write_text(runner)
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'imported_objects':len(deps)}))
