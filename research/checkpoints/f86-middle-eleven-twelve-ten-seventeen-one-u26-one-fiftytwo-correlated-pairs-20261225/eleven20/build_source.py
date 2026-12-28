from pathlib import Path
import json,ast
P=Path(__file__).resolve().parent
old=Path('/workspace/scratch/audit-seventeen-one-u26-one-eleven28-twentyone29-0001/SeventeenOneU26OneEleven28TwentyOneRows29.lean').read_text()
rows=json.loads(Path('/workspace/scratch/audit-seventeen-one-u26-one-eleven28-twentyone29-0001/EXACT_ROW_REDUCTION.json').read_text())['surviving_rows']
rows=[(q,tuple(r))for q,r in rows];survivors=[x for x in rows if x!=(11,(9,9,9,18,0,1,0))];assert len(survivors)==20
def lit(xs):return '[\n'+',\n'.join('    ('+str(q)+',('+','.join(map(str,r))+'))'for q,r in xs)+'\n  ]'
prefix=old[:old.index('private theorem one_one_one_large')]
prefix=prefix.replace('import SeventeenOneU26OneNine27Transitions2829\nimport OneDoubleGrowthPort','import SeventeenOneU26OneEleven28TwentyOneRows29\nimport SeventeenOneU26OneFourFutureTails30').replace('namespace P196.Research.SeventeenOneU26OneEleven28TwentyOneRows29','namespace P196.Research.SeventeenOneU26OneEleven28TwentyRows29')
prefix=prefix.replace('open P196.Research.OneDoubleGrowthPort','open P196.Research.OneDoubleGrowthPort\nopen P196.Research.SeventeenOneU26OneEleven28TwentyOneRows29\nopen P196.Research.SeventeenOneU26OneFourFutureTails30\nopen P196.Research.SeventeenOneU26OneForward27\nopen P196.Research.SeventeenOneU26OneNine27FutureFrame28')
defs='def ElevenTwentyRows29 : List (Nat × (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) :=\n  '+lit(survivors)+'\n\n'
helpers='''private theorem removed_row (t r q a b c : Nat)
    (h : (11,(9,t,r,q,a,b,c)) ∈ ElevenSurvivors29) :
    t=9 ∧ r=9 ∧ q=18 ∧ a=0 ∧ b=1 ∧ c=0 := by
  simpa [ElevenSurvivors29] using h

private theorem incoming_removed (t0 r0 a0 b0 c0 a b c : Nat)
    (h : ((11,t0,r0,11,a0,b0,c0),(9,9,9,18,a,b,c)) ∈ allowedPairs) :
    t0=2 ∧ r0=5 := by
  simp [allowedPairs] at h
  exact ⟨h.1,h.2.1⟩

private theorem nine_zero_one_zero (u t r q a b c : Nat)
    (hLower : 9 ≤ u) (hb : b ≤ 1)
    (hu : (u+a)/10=0) (ht : (t+b)/10=1) (hr : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : q=18 := by
  have hU : u=9 ∧ a=0 := by omega
  rcases hU with ⟨rfl,rfl⟩
  have hT : t=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using et
  subst t
  have hB : b=1 := by omega
  subst b
  have hR : r=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using er
  subst r
  have hC : c=0 := by omega
  subst c
  simpa only [Nat.reduceAdd,Nat.reduceMod] using eq

private theorem table_twenty (q0 u t r q a b c : Nat)
    (h : (q0,(u,t,r,q,a,b,c)) ∈ ElevenSurvivors29) (hNo : ¬(q0=11 ∧ u=9)) :
    (q0,(u,t,r,q,a,b,c)) ∈ ElevenTwentyRows29 := by
  simp [ElevenSurvivors29] at h
  rcases h with '''+' | '.join(['h']*21)+''' <;> simp_all [ElevenTwentyRows29]

'''
start=old.index('theorem same_u26_one_eleven28_twentyone_rows29');end=old.index(' := by',start)
header=old[start:end].replace('same_u26_one_eleven28_twentyone_rows29','same_u26_one_eleven28_twenty_rows29').replace('ElevenSurvivors29','ElevenTwentyRows29')
args='A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine'
future=Path('/workspace/scratch/audit-seventeen-one-u26-one-ten-four-four30-0001/SeventeenOneU26OneTenFourFour30.lean').read_text();a=future.index('  have hRows27 :=',future.index('theorem same_'));b=future.index('  have hNextQ :=',a)
futurepart='\n'.join('  '+line if line else '' for line in future[a:b].splitlines())+'\n'
body=''' := by
  intro hU28
  have hRows := same_u26_one_eleven28_twentyone_rows29 '''+args+''' hU28
  by_cases hRemoved : Q U L 28=11 ∧ U 29=9
  · obtain ⟨hQ28,hU29⟩ := hRemoved
    have hReduced := hRows
    rw [hQ28,hU29] at hReduced
    obtain ⟨hT29,hR29,hQ29,hUh30,hTh30,hRh30⟩ := removed_row _ _ _ _ _ _ hReduced
    obtain ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,_,hPairs⟩ :=
      same_u26_one_nine27_pairs28_29 '''+args+'''
    rw [hU28,hQ28,hU29,hT29,hR29,hQ29] at hPairs
    obtain ⟨hT28,hR28⟩ := incoming_removed _ _ _ _ _ _ _ _ hPairs
    have hA28 : A 28=11 := hA28U.trans hU28
    have hP28 : P 28=1 := Nat.add_right_cancel
      (show P 28+10=1+10 from hP28U.trans hU28)
    have hPort := same_one_double_growth_port A P U V W 28 hA hP hWV
      (Nat.lt_of_lt_of_le (by decide : 29 < 30) hV30) hGrowA hGrowP hAP hPU
      hA0 hA28 hAl29 hP28 hPl29 (by simpa only [hU29] using (by decide : 5 ≤ 9))
    have hLower : 9 ≤ U 30 := by
      have he := hPort.2.1 ⟨by simpa only [hU29] using (by decide : 5 ≤ 9),by simpa only [hU29] using (by decide : 9 ≤ 9)⟩
      simpa only [hU29] using he.1
    have h28L : 28 ≤ L := Nat.le_trans (by decide : 28 ≤ 32) hL32
    have h30L : 30 < L := Nat.lt_of_lt_of_le (by decide : 30 < 32) hL32
    have ub28 := row_bit U L 28 hU h28L
    have tb28 := row_bit (T U L) L 28 hT h28L
    have rb28 := row_bit (R U L) L 28 hR h28L
    have ul29 : carry U 29=1 := by rw [row_low U 28,hU28]; omega
    have tl29 : carry (T U L) 29=0 := by
      rw [row_low (T U L) 28,hT28]
      exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left tb28 2) (by decide : 2+1<10))
    have rl29 : carry (R U L) 29=0 := by
      rw [row_low (R U L) 28,hR28]
      exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left rb28 5) (by decide : 5+1<10))
    have ul30 : carry U 30=1 := by rw [row_low U 29,hU29,ul29]
    have tl30 : carry (T U L) 30=0 := by rw [row_low (T U L) 29,hT29,tl29]
    have rl30 : carry (R U L) 30=0 := by rw [row_low (R U L) 29,hR29,rl29]
    have tb31 := row_bit (T U L) L (L-31) hT (Nat.sub_le L 31)
    have hu30 := row_high U L 30 hU h30L
    have ht30 := row_high (T U L) L 30 hT h30L
    have hr30 := row_high (R U L) L 30 hR h30L
    have et30 : T U L 30=(U 30+1)%10+(U 30+carry U (L-31))%10 := by
      simpa only [T,ul30] using row_ng U L 30 hU h30L hcU
    have er30 : R U L 30=T U L 30%10+(T U L 30+carry (T U L) (L-31))%10 := by
      simpa only [R,tl30,Nat.add_zero] using row_ng (T U L) L 30 hT h30L hcT
    have eq30 : Q U L 30=R U L 30%10+(R U L 30+carry (R U L) (L-31))%10 := by
      simpa only [Q,rl30,Nat.add_zero] using row_ng (R U L) L 30 hR h30L hcR
    have hQ30 := nine_zero_one_zero _ _ _ _ _ _ _ hLower tb31
      (hu30.symm.trans hUh30) (ht30.symm.trans hTh30) (hr30.symm.trans hRh30) et30 er30 eq30
'''+futurepart+'''    have hBad := future_four_bad_tails (Q U L) L hQ hB
      (Nat.le_trans (by decide : 31 ≤ 32) hL32) hcQ hcB hcC hsmall hQ27 ql28 bl28 cl28
    exact False.elim (hBad (Or.inl ⟨hQ28,hQ29,hQ30⟩))
  · exact table_twenty _ _ _ _ _ _ _ _ hRows hRemoved

#print axioms same_u26_one_eleven28_twenty_rows29
end P196.Research.SeventeenOneU26OneEleven28TwentyRows29
'''
module='SeventeenOneU26OneEleven28TwentyRows29';s=prefix+defs+helpers+header+body;(P/(module+'.lean')).write_text(s)
audit='import '+module+'\nnamespace P196.Research.ElevenTwentyAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nopen P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n'+header.replace('theorem same_u26_one_eleven28_twenty_rows29','example').replace('ElevenTwentyRows29',lit(survivors))+' := by\n  exact same_u26_one_eleven28_twenty_rows29 '+args+'\n#print axioms same_u26_one_eleven28_twenty_rows29\nend P196.Research.ElevenTwentyAudit\n'
(P/(module+'Audit.lean')).write_text(audit)
r=Path('/workspace/scratch/audit-seventeen-one-u26-one-eleven28-twentyone29-0001/verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneEleven28TwentyOneRows29'","module = '"+module+"'")
assert "module = '"+module+"'" in r
deps=[('/workspace/scratch/audit-seventeen-one-u26-one-eleven28-twentyone29-0001','SeventeenOneU26OneEleven28TwentyOneRows29'),('/workspace/scratch/audit-seventeen-one-u26-one-four-future-tails30-0001','SeventeenOneU26OneFourFutureTails30')]
lines=''
for directory,m in deps:
 report=json.loads(Path(directory,'LEAN_VERIFICATION.json').read_text());assert report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
 lines+=f"dependency_objects['{directory}/{m}.olean'] = '{report['object']['sha256']}'\n"
ix=r.index('for path, expected in dependency_objects.items():');r=r[:ix]+lines+r[ix:]
r=r.replace("env['LEAN_PATH'] = os.pathsep.join([str(root),","env['LEAN_PATH'] = os.pathsep.join([str(root),"+','.join(repr(d)for d,m in deps)+',')
(P/'verify_three_stages.py').write_text(r)
(P/'EXACT_ROW_REDUCTION.json').write_text(json.dumps({'before_rows':rows,'removed_row':[11,[9,9,9,18,0,1,0]],'surviving_rows':survivors,'count':20,'scope':'Guarded U28=11 with all original SAME actual-history hypotheses. The final exclusion uses actual future Q/B/C/D, not only U/T/R arithmetic.'},indent=2)+'\n')
print(json.dumps({'source':len(s.encode()),'audit':len(audit.encode()),'rows':20}))
