from pathlib import Path
import shutil,json
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneComplementarySixteen32';r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1
h=P/'failed_attempt2';h.mkdir()
for n in [m+'.lean',m+'Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','SOURCE_SCOPE.json','PUBLIC_TYPES.json','SOURCE_REPAIR_DELTA.json']:shutil.copy2(P/n,h/n)
s=P.joinpath(m+'.lean').read_text();old=s
newprivate='''private theorem zero_pair_impossible (u t a b : Nat)
    (hu : 9≤u) (ha : a≤1) (hU : (u+a)/10=0) (hT : (t+b)/10=0)
    (et : t=u%10+(u+a)%10) : False := by
  have un : u=9 := by omega
  have an : a=0 := by omega
  rw [un,an] at et
  have tn : t=18 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using et
  omega

'''
newproof='''  have badT : ¬(U 32=6 ∧ carry U (L-33)=0 ∧ carry (T U L) (L-33)=0) := by
    rintro ⟨u6,hu0,ht0⟩
    have unext := nextLower u6
    have ul33 : carry U 33=0 := by rw [row_low U 32,u6,ul32]
    have ab := row_bit U L (L-34) hU (Nat.sub_le L 34)
    have un : (U 33+carry U (L-34))/10=0 := by
      simpa only [hu0] using (row_high U L 33 hU h33L).symm
    have tn : (T U L 33+carry (T U L) (L-34))/10=0 := by
      simpa only [ht0] using (row_high (T U L) L 33 hT h33L).symm
    have te : T U L 33=U 33%10+(U 33+carry U (L-34))%10 := by
      simpa only [T,ul33,Nat.add_zero] using row_ng U L 33 hU h33L hcU
    exact zero_pair_impossible _ _ _ _ unext ab un tn te
'''
ops=[{'before':'private theorem zero_outer_impossible','after':newprivate+'private theorem zero_outer_impossible'},
 {'before':'    (bad : ¬(u=6 ∧ a=0 ∧ c=0)) : (p,u,t,r,q,a,b,c) ∈ SixteenRows4 := by','after':'    (badT : ¬(u=6 ∧ a=0 ∧ b=0))\n    (bad : ¬(u=6 ∧ a=0 ∧ c=0)) : (p,u,t,r,q,a,b,c) ∈ SixteenRows4 := by'},
 {'before':'  have bad : ¬(U 32=6 ∧ carry U (L-33)=0 ∧ carry (R U L) (L-33)=0) := by','after':newproof+'  have bad : ¬(U 32=6 ∧ carry U (L-33)=0 ∧ carry (R U L) (L-33)=0) := by'},
 {'before':'reduced_rows _ _ _ _ _ _ _ _ rows lower32 p6 p9 bad','after':'reduced_rows _ _ _ _ _ _ _ _ rows lower32 p6 p9 badT bad'}]
for op in ops:assert s.count(op['before'])==1;s=s.replace(op['before'],op['after'])
b=s
for op in reversed(ops):assert b.count(op['after'])==1;b=b.replace(op['after'],op['before'])
assert b==old;P.joinpath(m+'.lean').write_text(s)
P.joinpath('SECOND_REFLECTED_OBSTRUCTION_CORRECTION.json').write_text(json.dumps({'schema':1,'operations':ops,'complete_inverse':True,'public_type_literal_audit_unchanged':True,'observed_missing_condition':'The Q32=14 tuple has reflected R cut1, so the prior U/R-zero obstruction alone does not remove it. The separate actual U/T-zero obstruction now supplies the missing case. The unchanged four-row public claim was not previously established.'},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:P.joinpath(n).unlink()
