from pathlib import Path
import json,ast
P=Path(__file__).resolve().parent
old=Path('/workspace/scratch/audit-seventeen-one-u26-one-ten28-sixteen29-0001/SeventeenOneU26OneTen28SixteenRows29.lean').read_text()
supplier=Path('/workspace/scratch/audit-seventeen-one-u26-one-nine27-scalar2829-0001/SeventeenOneU26OneNine27Scalar2829.lean').read_text();a=supplier.index('[',supplier.index('def allowedPairs'));b=supplier.index(']',a)+1
pairs=ast.literal_eval(supplier[a:b]);rows=[(a[3],tuple(b))for a,b in pairs if a[0]==12]
dead={(18,(9,9,18,16,0,0,0)),(9,(4,10,0,2,1,0,1)),(9,(4,10,1,4,1,1,1)),(9,(6,13,6,13,0,0,0))}
survivors=[x for x in rows if x not in dead];assert len(rows)==20 and len(survivors)==16
def lit(xs):return '[\n'+',\n'.join('    ('+str(q)+',('+','.join(map(str,r))+'))'for q,r in xs)+'\n  ]'
prefix=old[:old.index('private def TenCandidates29')]
prefix=prefix.replace('import SeventeenOneU26OneQ28TwoExclusion\nimport ZeroDoubleGrowthPort','import SeventeenOneU26OneNine27Transitions2829\nimport TwoDoubleGrowthPort\nimport SeventeenOneU26OneFourFutureTails30').replace('SeventeenOneU26OneTen28SixteenRows29','SeventeenOneU26OneTwelve28SixteenRows29')
prefix=prefix.replace('open P196.Research.SeventeenOneU26OneNine27TenNineExclusion\n','').replace('open P196.Research.SeventeenOneU26OneQ28TwoExclusion\n','').replace('open P196.Research.ZeroDoubleGrowthPort','open P196.Research.TwoDoubleGrowthPort\nopen P196.Research.SeventeenOneU26OneFourFutureTails30\nopen P196.Research.SeventeenOneU26OneForward27\nopen P196.Research.SeventeenOneU26OneNine27FutureFrame28')
helpers='''private theorem one_zero_one_nine (u t r q a b c : Nat)
    (hUpper : u≤12) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hu : (u+a)/10=1) (ht : (t+b)/10=0) (hr : (r+c)/10=1)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : q=9 := by
  have hU : u=9 ∨ u=10 ∨ u=11 ∨ u=12 := by omega
  have hA : a=0 ∨ a=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  have hUA : u=9 ∧ a=1 ∧ b=0 := by
    rcases hU with hU | hU | hU | hU <;> rcases hA with hA | hA <;> rcases hB with hB | hB <;>
      subst u a b <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;> omega
  rcases hUA with ⟨rfl,rfl,rfl⟩
  have hT : t=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using et
  subst t
  have hR : r=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using er
  subst r
  have hC : c=1 := by omega
  subst c
  simpa only [Nat.reduceAdd,Nat.reduceMod] using eq

private theorem three_zero_eighteen (u t r q a b c : Nat)
    (hLower : 4≤u) (ha : a≤1) (hb : b≤1)
    (hu : (u+a)/10=0) (ht : (t+b)/10=0) (hr : (r+c)/10=0)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : q=18 := by
  have hSmall := two_zero_small u t a b hu ht et
  have hU : u=4 := by omega
  subst u
  have hA : a=0 ∨ a=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  have hAB : a=1 ∧ b=0 := by
    rcases hA with hA | hA <;> rcases hB with hB | hB <;>
      subst a b <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;> omega
  rcases hAB with ⟨rfl,rfl⟩
  have hT : t=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using et
  subst t
  have hR : r=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using er
  subst r
  have hC : c=0 := by omega
  subst c
  simpa only [Nat.reduceAdd,Nat.reduceMod] using eq

private theorem low_one_three_zero_false (u t r a b c : Nat)
    (hLower : 7≤u) (ha : a≤1) (hb : b≤1)
    (hu : (u+a)/10=0) (ht : (t+b)/10=0) (hr : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10) : False := by
  have hU : u=7 ∨ u=8 ∨ u=9 := by omega
  have hA : a=0 ∨ a=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  rcases hU with hU | hU | hU <;> rcases hA with hA | hA <;> rcases hB with hB | hB <;>
    subst u a b <;> simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;> omega

'''
tables='private def TwelveCandidates29 : List (Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=\n  '+lit(rows)+'\n\ndef TwelveSurvivors29 : List (Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=\n  '+lit(survivors)+'\n\n'
selectors='''private theorem table_twelve (t0 r0 q0 a0 b0 c0 u t r q a b c : Nat)
    (h : ((12,t0,r0,q0,a0,b0,c0),(u,t,r,q,a,b,c)) ∈ allowedPairs) :
    (q0,(u,t,r,q,a,b,c)) ∈ TwelveCandidates29 ∧ t0=4 := by
  simp [allowedPairs] at h
  rcases h with '''+' | '.join(['h']*20)+''' <;> simp_all [TwelveCandidates29]

private theorem select_twelve (q0 u t r q a b c v tt rr qq x y z n : Nat)
    (h : (q0,(u,t,r,q,a,b,c)) ∈ TwelveCandidates29)
    (hFour : u=4 → v≤12) (hSix : u=6 → 4≤v) (hNine : u=9 → 7≤v)
    (hx : x≤1) (hy : y≤1) (hz : z≤1) (hn : n≤1)
    (hu : a=(v+x)/10) (ht : b=(tt+y)/10) (hr : c=(rr+z)/10)
    (et : tt=(v+(u+1)/10)%10+(v+x)%10)
    (er : rr=(tt+t/10)%10+(tt+y)%10)
    (eq : qq=(rr+(r+n)/10)%10+(rr+z)%10)
    (hBad : ¬((q0=11 ∧ q=18 ∧ qq=18) ∨ (q0=9 ∧ q=2 ∧ qq=9) ∨
      (q0=18 ∧ q=16 ∧ qq=18) ∨ (q0=9 ∧ q=13 ∧ qq=18))) :
    (q0,(u,t,r,q,a,b,c)) ∈ TwelveSurvivors29 := by
  simp [TwelveCandidates29] at h
  rcases h with '''+' | '.join(['h']*20)+'''
  all_goals rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals first
    | exact (by decide)
    | (have hN : n=0 ∨ n=1 := by omega
       rcases hN with rfl | rfl
       all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at et er eq
       all_goals first
         | (have hUpper := hFour rfl
            have hLarge := one_one_one_large v tt rr x y z hx hy hz hu.symm ht.symm hr.symm et er
            exact False.elim (by omega))
         | (have hUpper := hFour rfl
            have hQ := one_zero_one_nine v tt rr qq x y z hUpper hx hy hz hu.symm ht.symm hr.symm et er eq
            exact False.elim (hBad (Or.inr (Or.inl ⟨rfl,rfl,hQ⟩))))
         | (have hLower := hSix rfl
            have hQ := three_zero_eighteen v tt rr qq x y z hLower hx hy hu.symm ht.symm hr.symm et er eq
            exact False.elim (hBad (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,hQ⟩)))))
         | (have hLower := hNine rfl
            exact False.elim (low_one_three_zero_false v tt rr x y z hLower hx hy hu.symm ht.symm hr.symm et er)))

'''
a=old.index('theorem same_u26_one_ten28_sixteen_rows29');b=old.index(' := by',a)
header=old[a:b].replace('same_u26_one_ten28_sixteen_rows29','same_u26_one_twelve28_sixteen_rows29').replace('U 28 = 10 →','U 28 = 12 →').replace('TenSurvivors29','TwelveSurvivors29')
args='A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine'
fut=Path('/workspace/scratch/audit-seventeen-one-u26-one-ten-four-four30-0001/SeventeenOneU26OneTenFourFour30.lean').read_text();a=fut.index('  have hRows27 :=',fut.index('theorem same_'));b=fut.index('  have hNextQ :=',a);futurepart=fut[a:b]
body=''' := by
  intro hU28
  obtain ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,_,hPairs⟩ :=
    same_u26_one_nine27_pairs28_29 '''+args+'''
  rw [hU28] at hPairs
  obtain ⟨hCandidates,hT28⟩ := table_twelve _ _ _ _ _ _ _ _ _ _ _ _ _ hPairs
  have hA28 : A 28=12 := hA28U.trans hU28
  have hP28 : P 28=2 := Nat.add_right_cancel (show P 28+10=2+10 from hP28U.trans hU28)
  have hPort := same_two_double_growth_port A P U V W 28 hA hP hWV
    (Nat.lt_of_lt_of_le (by decide : 29<30) hV30) hGrowA hGrowP hAP hPU hA28 hAl29 hP28 hPl29
  have h28L : 28≤L := Nat.le_trans (by decide : 28≤32) hL32
  have h29L : 29≤L := Nat.le_trans (by decide : 29≤32) hL32
  have h30L : 30<L := Nat.lt_of_lt_of_le (by decide : 30<32) hL32
  have ub28 := row_bit U L 28 hU h28L
  have tb28 := row_bit (T U L) L 28 hT h28L
  have rn29 := row_bit (R U L) L 29 hR h29L
  have ul29 : carry U 29=1 := by rw [row_low U 28,hU28]; omega
  have tl29 : carry (T U L) 29=0 := by
    rw [row_low (T U L) 28,hT28]
    exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left tb28 4) (by decide : 4+1<10))
  have ul30 : carry U 30=(U 29+1)/10 := by rw [row_low U 29,ul29]
  have tl30 : carry (T U L) 30=T U L 29/10 := by rw [row_low (T U L) 29,tl29,Nat.add_zero]
  have rl30 : carry (R U L) 30=(R U L 29+carry (R U L) 29)/10 := row_low (R U L) 29
  have ub31 := row_bit U L (L-31) hU (Nat.sub_le L 31)
  have tb31 := row_bit (T U L) L (L-31) hT (Nat.sub_le L 31)
  have rb31 := row_bit (R U L) L (L-31) hR (Nat.sub_le L 31)
  have hu30 := row_high U L 30 hU h30L
  have ht30 := row_high (T U L) L 30 hT h30L
  have hr30 := row_high (R U L) L 30 hR h30L
  have et30 : T U L 30=(U 30+(U 29+1)/10)%10+(U 30+carry U (L-31))%10 := by
    simpa only [T,ul30] using row_ng U L 30 hU h30L hcU
  have er30 : R U L 30=(T U L 30+T U L 29/10)%10+(T U L 30+carry (T U L) (L-31))%10 := by
    simpa only [R,tl30] using row_ng (T U L) L 30 hT h30L hcT
  have eq30 : Q U L 30=(R U L 30+(R U L 29+carry (R U L) 29)/10)%10+(R U L 30+carry (R U L) (L-31))%10 := by
    simpa only [Q,rl30] using row_ng (R U L) L 30 hR h30L hcR
'''+futurepart+'''  have hBad := future_four_bad_tails (Q U L) L hQ hB
    (Nat.le_trans (by decide : 31≤32) hL32) hcQ hcB hcC hsmall hQ27 ql28 bl28 cl28
  exact select_twelve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCandidates
    (fun h => (hPort.1 h).2) (fun h => (hPort.2.1 h).2) (fun h => (hPort.2.2 h).2)
    ub31 tb31 rb31 rn29 hu30 ht30 hr30 et30 er30 eq30 hBad

#print axioms same_u26_one_twelve28_sixteen_rows29
end P196.Research.SeventeenOneU26OneTwelve28SixteenRows29
'''
module='SeventeenOneU26OneTwelve28SixteenRows29';s=prefix+helpers+tables+selectors+header+body;(P/(module+'.lean')).write_text(s)
audit='import '+module+'\nnamespace P196.Research.TwelveSixteenAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nopen P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n'+header.replace('theorem same_u26_one_twelve28_sixteen_rows29','example').replace('TwelveSurvivors29',lit(survivors))+' := by\n  exact same_u26_one_twelve28_sixteen_rows29 '+args+'\n#print axioms same_u26_one_twelve28_sixteen_rows29\nend P196.Research.TwelveSixteenAudit\n'
(P/(module+'Audit.lean')).write_text(audit)
r=Path('/workspace/scratch/audit-seventeen-one-u26-one-eleven28-twenty29-0001/verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneEleven28TwentyRows29'","module = '"+module+"'")
report=json.loads(Path('/workspace/scratch/audit-same-two-double-growth-port-0001/LEAN_VERIFICATION.json').read_text());assert report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
line="dependency_objects['/workspace/scratch/audit-same-two-double-growth-port-0001/TwoDoubleGrowthPort.olean'] = '"+report['object']['sha256']+"'\n"
ix=r.index('for path, expected in dependency_objects.items():');r=r[:ix]+line+r[ix:]
r=r.replace("env['LEAN_PATH'] = os.pathsep.join([str(root),","env['LEAN_PATH'] = os.pathsep.join([str(root),'/workspace/scratch/audit-same-two-double-growth-port-0001',")
(P/'verify_three_stages.py').write_text(r)
(P/'EXACT_ROW_REDUCTION.json').write_text(json.dumps({'candidate_rows':rows,'removed_rows':sorted(dead),'surviving_rows':survivors,'count':16,'scope':'Guarded U28=12 with all previous SAME actual-history hypotheses. Boundary V=30 is retained; only P emission at30<W is used.'},indent=2)+'\n')
print(json.dumps({'source':len(s.encode()),'audit':len(audit.encode()),'rows':16}))
