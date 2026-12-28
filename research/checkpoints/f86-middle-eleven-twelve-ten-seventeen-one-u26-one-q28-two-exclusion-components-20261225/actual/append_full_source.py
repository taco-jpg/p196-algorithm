import ast,pathlib,re
P=pathlib.Path(__file__).resolve().parent;M='SeventeenOneU26OneQ28TwoExclusion'
base=pathlib.Path('/workspace/scratch/audit-seventeen-one-u26-one-nine27-transitions-0001/SeventeenOneU26OneNine27Transitions2829.lean').read_text()
head=base[base.index('theorem same_u26_one_nine27_pairs28_29'):base.index(' :\n    30 ≤ V',base.index('theorem same_u26_one_nine27_pairs28_29'))].replace('theorem same_u26_one_nine27_pairs28_29','theorem same_u26_one_nine27_q28_two_excluded')
args='A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine'
copied=base[base.index('  have hRows27 :='):base.index('  have hAh29b :=')]
body=''' : Q U L 28 ≠ 2 := by
  intro hQ28
  obtain ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,_,hPairs⟩ :=
    same_u26_one_nine27_pairs28_29 '''+args+'''
  rw [hQ28] at hPairs
  obtain ⟨hU28,hT28,hR28,hUh29,hTh29,hRh29⟩ := table_two_incoming _ _ _ _ _ _ _ _ _ _ _ _ _ hPairs
  have hNotNine := same_u26_one_nine27_ten_nine_excluded '''+args+''' hU28
  rw [hU28,hT28,hR28,hUh29,hTh29,hRh29] at hPairs
  have hRows := table_two_rows _ _ _ _ _ _ _ hPairs hNotNine
  obtain ⟨hU29pos,hU29four,hT29nine⟩ := two_rows_bounds _ _ _ _ _ _ _ hRows
  have hA28 : A 28 = 10 := hA28U.trans hU28
  have hP28 : P 28 = 0 := Nat.add_right_cancel
    (show P 28 + 10 = 0 + 10 from hP28U.trans hU28)
  obtain ⟨hV31,hPort⟩ := same_ten_ancestor_port30 A P U V W hA hP hV30 hWV
    hGrowA hGrowP hAP hPU hA0 hA28 hAl29 hP28 hPl29 hU29pos
  have hL31 : 31 ≤ L := Nat.le_trans (by decide : 31 ≤ 32) hL32
  have h30L : 30 < L := Nat.lt_of_lt_of_le (by decide : 30 < 32) hL32
  have h28L : 28 ≤ L := Nat.le_trans (by decide : 28 ≤ 32) hL32
  have ub28 := row_bit U L 28 hU h28L
  have tb28 := row_bit (T U L) L 28 hT h28L
  have rb28 := row_bit (R U L) L 28 hR h28L
  have ul29 : carry U 29 = 1 := by rw [row_low U 28,hU28]; exact ten_bit_div _ ub28
  have tl29 : carry (T U L) 29 = 0 := by rw [row_low (T U L) 28,hT28]; exact small_bit_div 0 _ (by decide) tb28
  have rl29 : carry (R U L) 29 = 0 := by rw [row_low (R U L) 28,hR28]; exact small_bit_div 0 _ (by decide) rb28
  have ul30 : carry U 30 = 0 := by
    rw [row_low U 29,ul29]
    exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hU29four 1) (by decide : 4 + 1 < 10))
  have tl30 : carry (T U L) 30 = 0 := by
    rw [row_low (T U L) 29,tl29,Nat.add_zero]
    exact Nat.div_eq_of_lt (Nat.lt_succ_of_le hT29nine)
  have rl30 : carry (R U L) 30 = R U L 29 / 10 := by rw [row_low (R U L) 29,rl29,Nat.add_zero]
  have ub31 := row_bit U L (L - 31) hU (Nat.sub_le L 31)
  have tb31 := row_bit (T U L) L (L - 31) hT (Nat.sub_le L 31)
  have rb31 := row_bit (R U L) L (L - 31) hR (Nat.sub_le L 31)
  have hu30 : carry U (L - 30) = (U 30 + carry U (L - 31)) / 10 := row_high U L 30 hU h30L
  have ht30 : carry (T U L) (L - 30) = (T U L 30 + carry (T U L) (L - 31)) / 10 := row_high (T U L) L 30 hT h30L
  have hr30 : carry (R U L) (L - 30) = (R U L 30 + carry (R U L) (L - 31)) / 10 := row_high (R U L) L 30 hR h30L
  have et30 : T U L 30 = U 30 % 10 + (U 30 + carry U (L - 31)) % 10 := by
    simpa only [T,ul30,Nat.add_zero] using row_ng U L 30 hU h30L hcU
  have er30 : R U L 30 = T U L 30 % 10 + (T U L 30 + carry (T U L) (L - 31)) % 10 := by
    simpa only [R,tl30,Nat.add_zero] using row_ng (T U L) L 30 hT h30L hcT
  have hNines (hu : carry U (L - 30) = 1) (ht : carry (T U L) (L - 30) = 1)
      (hr : carry (R U L) (L - 30) = 1) (hUpper : U 30 ≤ 12) :
      U 30 = 9 ∧ T U L 30 = 9 ∧ R U L 30 = 9 ∧
      carry U (L - 31) = 1 ∧ carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 1 :=
    three_one_back_nines _ _ _ _ _ _ hUpper ub31 tb31 rb31
      (hu30.symm.trans hu) (ht30.symm.trans ht) (hr30.symm.trans hr) et30 er30
  have hSmall (hu : carry U (L - 30) = 0) (ht : carry (T U L) (L - 30) = 0)
      (hr : carry (R U L) (L - 30) = 0) : U 30 ≤ 2 :=
    three_zero_back_small _ _ _ _ _ _ (hu30.symm.trans hu) (ht30.symm.trans ht) (hr30.symm.trans hr) et30 er30
'''+copied+'''
  obtain ⟨ql28,bl28,cl28⟩ := future_low28 (Q U L) L hQ hB
    (Nat.le_trans (by decide : 30 ≤ 32) hL32) hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hQ26 hQ27
  rcases hRows with h | h | h | h
  · obtain ⟨u29,t29,r29,q29,uh,th,rh⟩ := h
    obtain ⟨_,_,r30,_,_,rh31⟩ := hNines uh th rh (hPort.1 (Or.inl u29))
    have q30 : Q U L 30 = 9 := by
      simpa only [Q,rl30,r29,r30,rh31] using row_ng (R U L) L 30 hR h30L hcR
    exact future_sixteen_two_nine_nine_impossible (Q U L) L hQ hB hL31 hcQ hcB hcC hsmall
      hQ27 hQ28 q29 q30 ql28 bl28 cl28
  · obtain ⟨u29,t29,r29,q29,uh,th,rh⟩ := h
    obtain ⟨_,_,r30,_,_,rh31⟩ := hNines uh th rh (hPort.1 (Or.inr u29))
    have q30 : Q U L 30 = 0 := by
      simpa only [Q,rl30,r29,r30,rh31] using row_ng (R U L) L 30 hR h30L hcR
    exact future_sixteen_two_seven_zero_impossible (Q U L) L hQ hB hL31 hcQ hcB hcC hsmall
      hQ27 hQ28 q29 q30 ql28 bl28 cl28
  · obtain ⟨u29,_,_,uh,th,rh⟩ := h
    exact (Nat.not_succ_le_self 2) (Nat.le_trans (hPort.2 (Or.inl u29)) (hSmall uh th rh))
  · obtain ⟨u29,_,_,uh,th,rh⟩ := h
    exact (Nat.not_succ_le_self 2) (Nat.le_trans (hPort.2 (Or.inr u29)) (hSmall uh th rh))

#print axioms same_ten_ancestor_port30
#print axioms same_u26_one_nine27_q28_two_excluded
end P196.Research.SeventeenOneU26OneQ28TwoExclusion
'''
s=P.joinpath(M+'.lean').read_text()+'\n'+head+body
P.joinpath(M+'.lean').write_text(s)
a='import '+M+'\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nopen P196.Research.'+M+'\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n'
for n in ['same_ten_ancestor_port30','same_u26_one_nine27_q28_two_excluded']:
 i=s.index('theorem '+n);j=s.index(' := by',i);t=s[i:j];bs=[]
 for b in re.findall(r'\(([A-Za-z][A-Za-z0-9_ ]*)\s*:',t):bs+=b.split()
 a+=t.replace('theorem '+n,'example',1)+' := '+n+' '+' '.join(bs)+'\n\n'
for n in ['same_ten_ancestor_port30','same_u26_one_nine27_q28_two_excluded']:a+='#print axioms '+n+'\n'
P.joinpath(M+'Audit.lean').write_text(a)
r=pathlib.Path('/workspace/scratch/audit-seventeen-one-u26-one-nine27-ten-nine-exclusion-0001/verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneNine27TenNineExclusion'","module = '"+M+"'")
i=r.index('dependency_objects = ')+len('dependency_objects = ');j=r.index('\n',i);deps=ast.literal_eval(r[i:j]);new={
'/workspace/scratch/audit-seventeen-one-u26-one-nine27-ten-nine-exclusion-0001/SeventeenOneU26OneNine27TenNineExclusion.olean':'88475560284b32629a7f00c75191dd086184f171119feb29898b92252d856fd1',
'/workspace/scratch/audit-seventeen-one-u26-one-q28-two-scalar30-0001/SeventeenOneU26OneQ28TwoScalar30.olean':'4af7cd73d4a3208dcccd8a6df03c90a6679bad33b51a177d91c28db2c58de0a7',
'/workspace/scratch/audit-seventeen-one-u26-one-q28-two-future30-0001/SeventeenOneU26OneQ28TwoFuture30.olean':'38ac0a174a27deb00a7ffe7f6d8a4fc5075d2b368ad603c02f8735892c8a8a3c'}
deps.update(new);r=r[:i]+repr(deps)+r[j:];r=r.replace('[str(root),','[str(root),'+','.join(repr(str(pathlib.Path(n).parent)) for n in new)+',',1)
P.joinpath('verify_three_stages.py').write_text(r)
print({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode()),'dependencies':len(deps)})
