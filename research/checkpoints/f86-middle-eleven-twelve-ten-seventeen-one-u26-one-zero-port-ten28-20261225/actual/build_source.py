from pathlib import Path
import json,re
p=Path(__file__).resolve().parent
oldp=Path('/workspace/scratch/audit-seventeen-one-u26-one-q28-two-exclusion-0001')
old=(oldp/'SeventeenOneU26OneQ28TwoExclusion.lean').read_text()
module='SeventeenOneU26OneTen28SixteenRows29'
tab=json.loads(Path('/workspace/scratch/audit-seventeen-one-u26-one-nine27-transitions-0001/EXACT_CORRELATED_PAIRS.json').read_text())['pairs']
cand=[(x['column28'][3],x['column29']) for x in tab if x['column28'][0]==10 and x['column28'][3]!=2]
removed={(3,(4,10,1,3,1,1,1)),(3,(5,12,5,11,1,1,1)),(3,(6,13,6,12,0,0,0)),(4,(6,14,9,9,1,1,1)),(4,(7,15,10,0,0,0,0)),(4,(7,15,10,1,0,0,1)),(4,(7,15,11,2,0,1,0)),(4,(8,17,14,9,0,0,1)),(4,(8,17,15,10,0,1,0)),(4,(9,9,9,9,0,1,1))}
surv=[x for x in cand if (x[0],tuple(x[1])) not in removed]
assert len(cand)==26 and len(surv)==16
def literal(xs):return '[\n    '+',\n    '.join('('+str(q)+',('+','.join(map(str,row))+'))' for q,row in xs)+'\n  ]'
candlit=literal(cand);survlit=literal(surv)
head='''import SeventeenOneU26OneQ28TwoExclusion
import ZeroDoubleGrowthPort

namespace P196.Research.SeventeenOneU26OneTen28SixteenRows29
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneNine27Scalar2829
open P196.Research.SeventeenOneU26OneNine27Transitions2829
open P196.Research.SeventeenOneU26OneNine27TenNineExclusion
open P196.Research.SeventeenOneU26OneQ28TwoExclusion
open P196.Research.ZeroDoubleGrowthPort
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''
helpers=old[old.index('private theorem row_bit'):old.index('private theorem small_bit_div')]
small='''private theorem one_one_one_large (u t r a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : (u + a) / 10 = 1) (ht : (t + b) / 10 = 1) (hr : (r + c) / 10 = 1)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10) : 17 ≤ u := by
  by_cases h : 17 ≤ u
  · exact h
  have hU : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  rcases hU with hU | hU | hU | hU | hU | hU | hU | hU <;> rcases hA with hA | hA <;>
    subst u a <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;> omega

private theorem two_zero_small (u t a b : Nat)
    (hu : (u + a) / 10 = 0) (ht : (t + b) / 10 = 0)
    (et : t = u % 10 + (u + a) % 10) : u ≤ 4 := by
  have h0 : u < 10 := by omega
  have h1 : u + a < 10 := by omega
  rw [Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] at et
  omega

private theorem zero_one_zero_small (u t r a b c : Nat)
    (hu : (u + a) / 10 = 0) (ht : (t + b) / 10 = 1) (hr : (r + c) / 10 = 0)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10) : u ≤ 7 := by
  have h0 : u < 10 := by omega
  have h1 : u + a < 10 := by omega
  rw [Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] at et
  have hT : t ≤ 18 := by omega
  omega

'''
defs='private def TenCandidates29 : List (Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=\n  '+candlit+'\n\ndef TenSurvivors29 : List (Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=\n  '+survlit+'\n\n'
proofs='''private theorem table_ten_candidates (t0 r0 q0 a0 b0 c0 u t r q a b c : Nat)
    (h : ((10,t0,r0,q0,a0,b0,c0),(u,t,r,q,a,b,c)) ∈ allowedPairs) (hTwo : q0 ≠ 2) :
    (q0,(u,t,r,q,a,b,c)) ∈ TenCandidates29 := by
  simp [allowedPairs] at h
  rcases h with '''+' | '.join(['h']*34)+''' <;> simp_all [TenCandidates29]

private theorem table_ten_incoming (t0 r0 q0 a0 b0 c0 u t r q a b c : Nat)
    (h : ((10,t0,r0,q0,a0,b0,c0),(u,t,r,q,a,b,c)) ∈ allowedPairs) (hTwo : q0 ≠ 2) :
    t0 = 0 ∧ r0 = 1 := by
  simp [allowedPairs] at h
  rcases h with '''+' | '.join(['h']*34)+''' <;> omega

private theorem ten_candidate_bounds (q0 u t r q a b c : Nat)
    (h : (q0,(u,t,r,q,a,b,c)) ∈ TenCandidates29) : 4 ≤ u ∧ u ≤ 9 := by
  simp [TenCandidates29] at h
  rcases h with '''+' | '.join(['h']*26)+''' <;> omega

private theorem select_ten_survivors (q0 u t r q a b c v tt rr x y z : Nat)
    (h : (q0,(u,t,r,q,a,b,c)) ∈ TenCandidates29) (hNotNine : u ≠ 9)
    (hLower : u + 1 ≤ v) (hUpper : v ≤ u + 10)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hu : a = (v + x) / 10) (ht : b = (tt + y) / 10) (hr : c = (rr + z) / 10)
    (et : tt = v % 10 + (v + x) % 10)
    (er : rr = (tt + t / 10) % 10 + (tt + y) % 10) :
    (q0,(u,t,r,q,a,b,c)) ∈ TenSurvivors29 := by
  simp [TenCandidates29] at h
  rcases h with '''+' | '.join(['h']*26)+'''
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals first
    | exact (by decide)
    | exact False.elim (hNotNine rfl)
    | (have hLarge := one_one_one_large v tt rr x y z hx hy hz hu.symm ht.symm hr.symm et
          (by simpa only [Nat.reduceDiv] using er)
       exact False.elim (by omega))
    | (have hSmall := two_zero_small v tt x y hu.symm ht.symm et
       exact False.elim (by omega))
    | (have hSmall := zero_one_zero_small v tt rr x y z hu.symm ht.symm hr.symm et
          (by simpa only [Nat.reduceDiv] using er)
       exact False.elim (by omega))

'''
args='A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine'
pos=old.index('theorem same_u26_one_nine27_q28_two_excluded')
public=old[pos:old.index(' := by',pos)].replace('same_u26_one_nine27_q28_two_excluded','same_u26_one_ten28_sixteen_rows29',1)
public=public.rsplit(': Q U L 28 ≠ 2',1)[0]+': U 28 = 10 →\n    (Q U L 28,(U 29,T U L 29,R U L 29,Q U L 29,carry U (L - 30),\n      carry (T U L) (L - 30),carry (R U L) (L - 30))) ∈ TenSurvivors29'
body=''' := by
  intro hU28
  obtain ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,_,hPairs⟩ :=
    same_u26_one_nine27_pairs28_29 '''+args+'''
  have hNotTwo := same_u26_one_nine27_q28_two_excluded '''+args+'''
  have hNotNine := same_u26_one_nine27_ten_nine_excluded '''+args+''' hU28
  rw [hU28] at hPairs
  have hCandidates := table_ten_candidates _ _ _ _ _ _ _ _ _ _ _ _ _ hPairs hNotTwo
  obtain ⟨hT28,hR28⟩ := table_ten_incoming _ _ _ _ _ _ _ _ _ _ _ _ _ hPairs hNotTwo
  obtain ⟨hU29lower,hU29upper⟩ := ten_candidate_bounds _ _ _ _ _ _ _ _ hCandidates
  have hU29eight : U 29 ≤ 8 := by omega
  have hA28 : A 28 = 10 := hA28U.trans hU28
  have hP28 : P 28 = 0 := Nat.add_right_cancel
    (show P 28 + 10 = 0 + 10 from hP28U.trans hU28)
  have hPort := same_zero_double_growth_port A P U V W 28 hA hP hWV
    (Nat.lt_of_lt_of_le (by decide : 29 < 30) hV30) hGrowA hGrowP hAP hPU
    hA0 hA28 hAl29 hP28 hPl29 (Nat.lt_of_lt_of_le (by decide : 0 < 4) hU29lower)
  have hUpper : U 30 ≤ U 29 + 10 := hPort.2.1 ⟨Nat.le_trans (by decide : 1 ≤ 4) hU29lower,hU29eight⟩
  have hLower : U 29 + 1 ≤ U 30 := hPort.2.2.1 ⟨Nat.le_trans (by decide : 3 ≤ 4) hU29lower,hU29eight⟩
  have h28L : 28 ≤ L := Nat.le_trans (by decide : 28 ≤ 32) hL32
  have h30L : 30 < L := Nat.lt_of_lt_of_le (by decide : 30 < 32) hL32
  have ub28 := row_bit U L 28 hU h28L
  have tb28 := row_bit (T U L) L 28 hT h28L
  have ul29 : carry U 29 = 1 := by rw [row_low U 28,hU28]; omega
  have tl29 : carry (T U L) 29 = 0 := by
    rw [row_low (T U L) 28,hT28,Nat.zero_add]
    exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt tb28 (by decide : 1 < 10))
  have ul30 : carry U 30 = 0 := by
    rw [row_low U 29,ul29]
    exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hU29eight 1) (by decide : 8 + 1 < 10))
  have tl30 : carry (T U L) 30 = T U L 29 / 10 := by rw [row_low (T U L) 29,tl29,Nat.add_zero]
  have ub31 := row_bit U L (L - 31) hU (Nat.sub_le L 31)
  have tb31 := row_bit (T U L) L (L - 31) hT (Nat.sub_le L 31)
  have rb31 := row_bit (R U L) L (L - 31) hR (Nat.sub_le L 31)
  have hu30 := row_high U L 30 hU h30L
  have ht30 := row_high (T U L) L 30 hT h30L
  have hr30 := row_high (R U L) L 30 hR h30L
  have et30 : T U L 30 = U 30 % 10 + (U 30 + carry U (L - 31)) % 10 := by
    simpa only [T,ul30,Nat.add_zero] using row_ng U L 30 hU h30L hcU
  have er30 : R U L 30 = (T U L 30 + T U L 29 / 10) % 10 + (T U L 30 + carry (T U L) (L - 31)) % 10 := by
    simpa only [R,tl30] using row_ng (T U L) L 30 hT h30L hcT
  exact select_ten_survivors _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCandidates hNotNine
    hLower hUpper ub31 tb31 rb31 hu30 ht30 hr30 et30 er30

#print axioms same_u26_one_ten28_sixteen_rows29
end P196.Research.SeventeenOneU26OneTen28SixteenRows29
'''
s=head+helpers+small+defs+proofs+public+body
(p/(module+'.lean')).write_text(s)
atype=public[public.index('\n    (A P U'):].replace('∈ TenSurvivors29','∈ '+survlit)
a='import '+module+'\nnamespace P196.Research.SeventeenOneU26OneTen28SixteenRows29Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nopen P196.Research.SeventeenOneU26OneTen28SixteenRows29\nset_option autoImplicit false\nset_option Elab.async false\nexample'+atype+' := by\n  simpa only [TenSurvivors29] using same_u26_one_ten28_sixteen_rows29 '+args+'\n#print axioms same_u26_one_ten28_sixteen_rows29\nend P196.Research.SeventeenOneU26OneTen28SixteenRows29Audit\n'
(p/(module+'Audit.lean')).write_text(a)
r=(oldp/'verify_three_stages.py').read_text().replace('SeventeenOneU26OneQ28TwoExclusion',module)
r=r.replace('for path, expected in dependency_objects.items():',"dependency_objects['/workspace/scratch/audit-seventeen-one-u26-one-q28-two-exclusion-0001/SeventeenOneU26OneQ28TwoExclusion.olean'] = 'da0fc7bc0085d45cfb39901b3ba04ba0469dc628bb1da05cb3ad24fd0810f173'\ndependency_objects['/workspace/scratch/audit-same-zero-double-growth-port-0001/ZeroDoubleGrowthPort.olean'] = '3cb4b64256c0e12ce3b132165590c8e9616b0cffad5e377588fbd0f25687f953'\nfor path, expected in dependency_objects.items():",1)
r=r.replace('[str(root),',"[str(root),'/workspace/scratch/audit-seventeen-one-u26-one-q28-two-exclusion-0001','/workspace/scratch/audit-same-zero-double-growth-port-0001',",1).replace('len(groups)==4','len(groups)==2')
(p/'verify_three_stages.py').write_text(r)
(p/'EXACT_ROW_REDUCTION.json').write_text(json.dumps({'candidate_rows':cand,'surviving_rows':surv,'excluded_rows':sorted((q,list(r))for q,r in removed),'scope':'U28=10 with the complete retained SAME U26=1,U27=9 history; all three current carry equations and the index-independent zero-double-growth port are used.'},indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode()),'candidate_rows':len(cand),'surviving_rows':len(surv)}))
