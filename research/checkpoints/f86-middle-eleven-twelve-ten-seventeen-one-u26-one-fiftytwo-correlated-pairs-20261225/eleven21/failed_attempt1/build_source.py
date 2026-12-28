from pathlib import Path
import json,ast
P=Path(__file__).resolve().parent
old=Path('/workspace/scratch/audit-seventeen-one-u26-one-ten28-sixteen29-0001/SeventeenOneU26OneTen28SixteenRows29.lean').read_text()
supplier=Path('/workspace/scratch/audit-seventeen-one-u26-one-nine27-scalar2829-0001/SeventeenOneU26OneNine27Scalar2829.lean').read_text()
begin=supplier.index('[',supplier.index('def allowedPairs'));end=supplier.index(']',begin)+1
checked_pairs=ast.literal_eval(supplier[begin:end]);assert len(checked_pairs)==83
rows=[(a[3],tuple(b)) for a,b in checked_pairs if a[0]==11]
dead={(12,(7,15,10,1,0,0,1)),(12,(7,16,13,7,1,1,1)),(12,(8,17,14,8,0,0,0)),(12,(8,17,15,10,0,1,0)),(13,(10,1,2,5,0,0,1)),(13,(10,1,3,6,0,1,0)),(13,(10,1,3,7,0,1,1)),(13,(10,2,4,9,1,0,1))}
survivors=[x for x in rows if x not in dead];assert len(rows)==29 and len(survivors)==21
def lit(xs):return '[\n'+',\n'.join('    ('+str(q)+',('+','.join(map(str,r))+'))'for q,r in xs)+'\n  ]'
prefix=old[:old.index('private def TenCandidates29')]
prefix=prefix.replace('import SeventeenOneU26OneQ28TwoExclusion\nimport ZeroDoubleGrowthPort','import SeventeenOneU26OneNine27Transitions2829\nimport OneDoubleGrowthPort').replace('SeventeenOneU26OneTen28SixteenRows29','SeventeenOneU26OneEleven28TwentyOneRows29')
prefix=prefix.replace('open P196.Research.SeventeenOneU26OneNine27TenNineExclusion\n','').replace('open P196.Research.SeventeenOneU26OneQ28TwoExclusion\n','').replace('open P196.Research.ZeroDoubleGrowthPort','open P196.Research.OneDoubleGrowthPort')
extra='''private theorem one_low_tzero_upper (u t a b : Nat)
    (ha : a ≤ 1) (hu : (u + a) / 10 = 1) (ht : (t + b) / 10 = 0)
    (et : t = (u + 1) % 10 + (u + a) % 10) : u ≤ 14 := by
  by_cases h : u ≤ 14
  · exact h
  have hs : u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  rcases hs with hs | hs | hs | hs | hs <;> rcases hA with hA | hA <;>
    subst u a <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;> omega

'''
tables='private def ElevenCandidates29 : List (Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=\n  '+lit(rows)+'\n\ndef ElevenSurvivors29 : List (Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=\n  '+lit(survivors)+'\n\n'
helpers='''private theorem table_eleven_candidates (t0 r0 q0 a0 b0 c0 u t r q a b c : Nat)
    (h : ((11,t0,r0,q0,a0,b0,c0),(u,t,r,q,a,b,c)) ∈ allowedPairs) :
    (q0,(u,t,r,q,a,b,c)) ∈ ElevenCandidates29 ∧ t0 ≤ 3 := by
  simp [allowedPairs] at h
  rcases h with '''+' | '.join(['h']*29)+''' <;> simp_all [ElevenCandidates29]

private theorem table_eleven_small (q0 u t r q a b c : Nat)
    (h : (q0,(u,t,r,q,a,b,c)) ∈ ElevenCandidates29) (hs : u < 5) :
    (q0,(u,t,r,q,a,b,c)) ∈ ElevenSurvivors29 := by
  simp [ElevenCandidates29] at h
  rcases h with '''+' | '.join(['h']*29)+''' <;> simp_all [ElevenSurvivors29]

private theorem select_eleven_survivors (q0 u t r q a b c v tt rr x y z : Nat)
    (h : (q0,(u,t,r,q,a,b,c)) ∈ ElevenCandidates29)
    (hRange : (5 ≤ u ∧ u ≤ 9) → u ≤ v ∧ v ≤ u + 9)
    (hTen : u = 10 → 15 ≤ v)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hu : a = (v + x) / 10) (ht : b = (tt + y) / 10) (hr : c = (rr + z) / 10)
    (et : tt = (v + (u + 1) / 10) % 10 + (v + x) % 10)
    (er : rr = (tt + t / 10) % 10 + (tt + y) % 10) :
    (q0,(u,t,r,q,a,b,c)) ∈ ElevenSurvivors29 := by
  simp [ElevenCandidates29] at h
  rcases h with '''+' | '.join(['h']*29)+'''
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at et er
  all_goals first
    | exact (by decide)
    | (have hBounds := hRange ⟨by decide,by decide⟩
       have hLarge := one_one_one_large v tt rr x y z hx hy hz hu.symm ht.symm hr.symm et er
       exact False.elim (by omega))
    | (have hBounds := hRange ⟨by decide,by decide⟩
       have hSmall := two_zero_small v tt x y hu.symm ht.symm et
       exact False.elim (by omega))
    | (have hBounds := hRange ⟨by decide,by decide⟩
       have hSmall := zero_one_zero_small v tt rr x y z hu.symm ht.symm hr.symm et er
       exact False.elim (by omega))
    | (have hLarge := hTen rfl
       exact False.elim (by omega))
    | (have hLarge := hTen rfl
       have hSmall := one_low_tzero_upper v tt x y hx hu.symm ht.symm et
       exact False.elim (by omega))

'''
start=old.index('theorem same_u26_one_ten28_sixteen_rows29');end=old.index(' := by',start)
header=old[start:end].replace('same_u26_one_ten28_sixteen_rows29','same_u26_one_eleven28_twentyone_rows29').replace('U 28 = 10 →','U 28 = 11 →').replace('TenSurvivors29','ElevenSurvivors29')
args='A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine'
body=''' := by
  intro hU28
  obtain ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,_,hPairs⟩ :=
    same_u26_one_nine27_pairs28_29 '''+args+'''
  rw [hU28] at hPairs
  obtain ⟨hCandidates,hT28bound⟩ := table_eleven_candidates _ _ _ _ _ _ _ _ _ _ _ _ _ hPairs
  by_cases hSmall : U 29 < 5
  · exact table_eleven_small _ _ _ _ _ _ _ _ hCandidates hSmall
  have hU29five : 5 ≤ U 29 := Nat.le_of_not_gt hSmall
  have hA28 : A 28 = 11 := hA28U.trans hU28
  have hP28 : P 28 = 1 := Nat.add_right_cancel
    (show P 28 + 10 = 1 + 10 from hP28U.trans hU28)
  have hPort := same_one_double_growth_port A P U V W 28 hA hP hWV
    (Nat.lt_of_lt_of_le (by decide : 29 < 30) hV30) hGrowA hGrowP hAP hPU
    hA0 hA28 hAl29 hP28 hPl29 hU29five
  have h28L : 28 ≤ L := Nat.le_trans (by decide : 28 ≤ 32) hL32
  have h30L : 30 < L := Nat.lt_of_lt_of_le (by decide : 30 < 32) hL32
  have ub28 := row_bit U L 28 hU h28L
  have tb28 := row_bit (T U L) L 28 hT h28L
  have ul29 : carry U 29 = 1 := by rw [row_low U 28,hU28]; omega
  have tl29 : carry (T U L) 29 = 0 := by
    rw [row_low (T U L) 28]
    exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add hT28bound tb28) (by decide : 3 + 1 < 10))
  have ul30 : carry U 30 = (U 29 + 1) / 10 := by rw [row_low U 29,ul29]
  have tl30 : carry (T U L) 30 = T U L 29 / 10 := by rw [row_low (T U L) 29,tl29,Nat.add_zero]
  have ub31 := row_bit U L (L - 31) hU (Nat.sub_le L 31)
  have tb31 := row_bit (T U L) L (L - 31) hT (Nat.sub_le L 31)
  have rb31 := row_bit (R U L) L (L - 31) hR (Nat.sub_le L 31)
  have hu30 := row_high U L 30 hU h30L
  have ht30 := row_high (T U L) L 30 hT h30L
  have hr30 := row_high (R U L) L 30 hR h30L
  have et30 : T U L 30 = (U 30 + (U 29 + 1) / 10) % 10 + (U 30 + carry U (L - 31)) % 10 := by
    simpa only [T,ul30] using row_ng U L 30 hU h30L hcU
  have er30 : R U L 30 = (T U L 30 + T U L 29 / 10) % 10 + (T U L 30 + carry (T U L) (L - 31)) % 10 := by
    simpa only [R,tl30] using row_ng (T U L) L 30 hT h30L hcT
  exact select_eleven_survivors _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCandidates hPort.2.1 hPort.2.2
    ub31 tb31 rb31 hu30 ht30 hr30 et30 er30

#print axioms same_u26_one_eleven28_twentyone_rows29
end P196.Research.SeventeenOneU26OneEleven28TwentyOneRows29
'''
module='SeventeenOneU26OneEleven28TwentyOneRows29';s=prefix+extra+tables+helpers+header+body
(P/(module+'.lean')).write_text(s)
audit='import '+module+'\nnamespace P196.Research.ElevenRows29Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nopen P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n'+header.replace('theorem same_u26_one_eleven28_twentyone_rows29','example').replace('ElevenSurvivors29',lit(survivors))+' := by\n  exact same_u26_one_eleven28_twentyone_rows29 '+args+'\n#print axioms same_u26_one_eleven28_twentyone_rows29\nend P196.Research.ElevenRows29Audit\n'
(P/(module+'Audit.lean')).write_text(audit)
r=Path('/workspace/scratch/audit-seventeen-one-u26-one-ten28-sixteen29-0001/verify_three_stages.py').read_text().replace('SeventeenOneU26OneTen28SixteenRows29',module)
idx=r.index('report = ')
r=r[:idx]+"dependency_objects['/workspace/scratch/audit-same-one-double-growth-port-0001/OneDoubleGrowthPort.olean'] = 'e819333904a1b5fd961f5a51eae403e6e6b54422e597ec85c7195a6fc56da072'\n"+r[idx:]
(P/'verify_three_stages.py').write_text(r)
(P/'EXACT_ROW_REDUCTION.json').write_text(json.dumps({'candidate_rows':rows,'removed_rows':sorted(dead),'surviving_rows':survivors,'count':21,'scope':'Guarded U28=11; all previous SAME actual-history hypotheses unchanged.'},indent=2)+'\n')
print(json.dumps({'source':len(s.encode()),'audit':len(audit.encode()),'rows':len(survivors)}))
