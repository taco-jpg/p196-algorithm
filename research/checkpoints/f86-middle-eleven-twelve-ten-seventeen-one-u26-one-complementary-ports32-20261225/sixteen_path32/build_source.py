from pathlib import Path
import ast,json,re
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneComplementarySixteen32';name='same_u26_one_complementary_sixteen32'
parent=Path('/workspace/scratch/audit-seventeen-one-u26-one-complementary-rows31-0001')
old=(parent/'SeventeenOneU26OneComplementaryRows31.lean').read_text()
st=old.index('theorem same_u26_one_complementary_rows31\n');head=old[st:old.index(' :\n',st)+2].replace('same_u26_one_complementary_rows31',name)
call=re.search(r'same_u26_one_twelve_nine_enters_complementary30 (A P U[^\n]+) hu28 hu29',old).group(1)
helpers=old[old.index('private theorem row_bit'):old.index('def ComplementaryRows17')]
scalars=old[old.index('private theorem finite_rows'):old.index('private theorem selected_q')]
rows=[(9,6,13,7,16,0,1,1),(9,6,14,8,18,1,0,1),(9,6,14,9,9,1,1,0),(11,9,9,9,9,0,1,0)]
lst='['+','.join('('+','.join(map(str,x))+')' for x in rows)+']'
prefix='''import SeventeenOneU26OneComplementaryRows31
import ComplementaryNineSevenPorts

namespace P196.Research.SeventeenOneU26OneComplementarySixteen32
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneComplementaryRows31
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.ComplementaryFutureNineStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''+helpers+scalars+'''private theorem nine_base (a b : Nat) (h : a+7=16+9*b) : a=9+9*b := by omega
private theorem sixteen_low (b : Nat) (hb : b≤1) : (16+b)/10=1 := by omega
private theorem sixteen_mod (b : Nat) (hb : b≤1) : (16+b)%10=6+b := by
  have h : b=0 ∨ b=1 := by omega
  rcases h with rfl | rfl <;> decide

private theorem finite_incoming : ∀ (p : Fin 19) (d : Fin 2),
    let k := (p.val+d.val)/10
    let u := (p.val+1)%10+6+k
    (u=6 → p.val=9 ∧ k=0) ∧
    (u=9 → (p.val=2 ∧ k=0) ∨ (p.val=11 ∧ k=1)) := by decide

private theorem incoming_ports (p d k u : Nat) (hp : p≤18) (hd : d≤1)
    (hk : k=(p+d)/10) (hu : u=(p+1)%10+6+k) :
    (u=6 → p=9 ∧ k=0) ∧ (u=9 → (p=2 ∧ k=0) ∨ (p=11 ∧ k=1)) := by
  subst k u
  exact finite_incoming ⟨p,Nat.lt_succ_of_le hp⟩ ⟨d,Nat.lt_succ_of_le hd⟩

private theorem finite_base9 : ∀ (a : Fin 19) (alpha delta : Fin 2),
    let beta := (a.val+delta.val)/10
    let p := (a.val+alpha.val)%10+(9+9*alpha.val+beta)%10
    alpha.val=(9+9*alpha.val+beta)/10 →
    p≠2 ∧
    (p=9 → a.val=9*beta ∧ (a.val+alpha.val)/10=beta) ∧
    (p=11 → a.val=2+9*beta ∧ (a.val+alpha.val)/10=beta) := by decide

private theorem base9_ports (a alpha beta delta p : Nat)
    (ha : a≤18) (halpha : alpha≤1) (hd : delta≤1)
    (hb : beta=(a+delta)/10) (hc : alpha=(9+9*alpha+beta)/10)
    (hp : p=(a+alpha)%10+(9+9*alpha+beta)%10) :
    p≠2 ∧ (p=9 → a=9*beta ∧ (a+alpha)/10=beta) ∧
    (p=11 → a=2+9*beta ∧ (a+alpha)/10=beta) := by
  subst beta p
  exact finite_base9 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨alpha,Nat.lt_succ_of_le halpha⟩
    ⟨delta,Nat.lt_succ_of_le hd⟩ hc

private theorem six_or_nine (u t r q a b c : Nat)
    (h : (u,t,r,q,a,b,c) ∈ ComplementaryRows17) (hl : 6≤u) : u=6 ∨ u=9 := by
  simp [ComplementaryRows17,Prod.mk.injEq] at h
  omega

private theorem six_t_large (t r q a b c : Nat)
    (h : (6,t,r,q,a,b,c) ∈ ComplementaryRows17) : 10≤t := by
  simp [ComplementaryRows17,Prod.mk.injEq] at h
  omega

private theorem zero_outer_impossible (u t r a b c : Nat)
    (hu : 9≤u) (ha : a≤1) (hb : b≤1)
    (hU : (u+a)/10=0) (hR : (r+c)/10=0)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10) : False := by
  have un : u=9 := by omega
  have an : a=0 := by omega
  rw [un,an] at et
  have tn : t=18 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using et
  have bs : b=0 ∨ b=1 := by omega
  rcases bs with b0 | b1
  · rw [tn,b0] at er
    simp only [Nat.reduceAdd,Nat.reduceMod] at er
    omega
  · rw [tn,b1] at er
    simp only [Nat.reduceAdd,Nat.reduceMod] at er
    omega

private theorem growing_nine_low_one_lower
    (P U : Nat → Nat) (W i : Nat) (hP : Admissible W P)
    (hi : i+1<W) (hg : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hp : P i=9) (hl : carry P i=1) (hh : carry P (W-i)=0) :
    9≤U (i+1) := by
  have hbit := row_bit P W (W-(i+1)) hP (Nat.sub_le _ _)
  have back := row_high P W i hP (by omega)
  rw [hp,hh] at back
  have hn : carry P (W-(i+1))=0 := by omega
  have ln : carry P (i+1)=1 := by rw [row_low P i,hp,hl]
  have he := row_grow P W i hP hi hg
  rw [hPU (i+1) (by omega),hp,hn,ln] at he
  simp only [Nat.reduceAdd,Nat.reduceMod] at he
  omega

def SixteenRows4 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := LIST

private theorem reduced_rows (p u t r q a b c : Nat)
    (h : (u,t,r,q,a,b,c) ∈ ComplementaryRows17) (hl : 6≤u)
    (p6 : u=6 → p=9) (p9 : u=9 → p=11)
    (bad : ¬(u=6 ∧ a=0 ∧ c=0)) : (p,u,t,r,q,a,b,c) ∈ SixteenRows4 := by
  simp [ComplementaryRows17,Prod.mk.injEq] at h
  simp [SixteenRows4,Prod.mk.injEq]
  omega

'''.replace('LIST',lst)
concl='''
    U 28=12 → U 29=9 → U 31=9 → P 31=16 →
    34≤V ∧ 36≤L ∧ carry A 33=carry A (V-32) ∧
    (P 32,U 32,T U L 32,R U L 32,Q U L 32,
      carry U (L-33),carry (T U L) (L-33),carry (R U L) (L-33)) ∈ SixteenRows4 ∧
    ((U 32=6 ∧ P 32=9 ∧ A 32=9*carry A (V-32) ∧ carry P (W-32)=0) ∨
      (U 32=9 ∧ P 32=11 ∧ A 32=2+9*carry A (V-32) ∧ carry P (W-32)=1)) ∧
    (U 32=6 → 9≤U 33) ∧
    (Q U L 32=9 →
      carry (Q U L) 32=1 ∧ carry (Q U L) (L-32)=carry (Q U L) (L-29) ∧
      nextColumns (Q U L) L 32=(9+carry (Q U L) (L-29))%10 ∧
      carry (nextColumns (Q U L) L) 32=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 32=1-carry (Q U L) (L-29))'''
proof=''' := by
  intro u28 u29 u31 p31
  obtain ⟨v32,l34,p30,a30,al31,u30,t30,r30,q30,ul31,tl31,rl31,rows31,ql30,qh30,b30,bl30,cl30,nine31⟩ :=
    same_u26_one_complementary_rows31 CALL u28 u29
  obtain ⟨t31,r31,q31,uh32,th32,rh32,ports31,al32,a31bal,ql31,qh31,b31,bl31,cl31⟩ := nine31 u31
  have a31 : A 31=9+9*carry A (V-31) := nine_base _ _ (by simpa only [p31] using a31bal)
  have h31A : 31<V := Nat.lt_of_lt_of_le (by decide : 31<32) v32
  have h32A := matched_successor_interior A V 31 h31A hA0 hGrowA al32
  have h32W : 32<W := Nat.lt_of_lt_of_le h32A (by omega)
  have h33W : 33<W := by omega
  have h32L : 32<L := Nat.lt_of_lt_of_le (by decide : 32<34) l34
  have h33L : 33<L := Nat.lt_of_lt_of_le (by decide : 33<34) l34
  have pbit := row_bit P W 31 hP (by omega)
  have pl32 : carry P 32=1 := by
    rw [row_low P 31,p31]
    exact sixteen_low _ pbit
  have pb32 := row_bit P W (W-32) hP (Nat.sub_le W 32)
  have ep32 : U 32=(P 32+1)%10+6+carry P (W-32) := by
    have he := row_grow P W 31 hP h32W hGrowP
    rw [hPU 32 (by omega),p31,pl32,sixteen_mod _ pb32] at he
    simpa only [Nat.add_assoc] using he
  have lower32 : 6≤U 32 := by omega
  have pd33 := row_bit P W (W-33) hP (Nat.sub_le W 33)
  have ph32 := row_high P W 32 hP h32W
  have pports := incoming_ports (P 32) (carry P (W-33)) (carry P (W-32)) (U 32)
    (hP.2.2.1 32 h32W) pd33 ph32 ep32
  have ul32 : carry U 32=1 := by rw [row_low U 31,u31,ul31]
  have tl32 : carry (T U L) 32=0 := by rw [row_low (T U L) 31,t31,tl31]
  have rl32 : carry (R U L) 32=1 := by rw [row_low (R U L) 31,r31,rl31]
  have qb := row_bit (Q U L) L (L-29) hQ (Nat.sub_le L 29)
  have f31 := future_nine_step_with_polarity (Q U L) L 31 (carry (Q U L) (L-29))
    hQ hB h32L hcQ hcB hcC hsmall qb q31 ql31 qh31 b31 bl31
    (by intro h; simpa only [h,Nat.sub_zero] using cl31)
  have ub33 := row_bit U L (L-33) hU (Nat.sub_le L 33)
  have tb33 := row_bit (T U L) L (L-33) hT (Nat.sub_le L 33)
  have rb33 := row_bit (R U L) L (L-33) hR (Nat.sub_le L 33)
  have uh : (U 32+carry U (L-33))/10=0 := by
    simpa only [uh32] using (row_high U L 32 hU h32L).symm
  have th : (T U L 32+carry (T U L) (L-33))/10=1 := by
    simpa only [th32] using (row_high (T U L) L 32 hT h32L).symm
  have rh : (R U L 32+carry (R U L) (L-33))/10=0 := by
    simpa only [rh32] using (row_high (R U L) L 32 hR h32L).symm
  have et : T U L 32=(U 32+1)%10+(U 32+carry U (L-33))%10 := by
    simpa only [T,ul32] using row_ng U L 32 hU h32L hcU
  have er : R U L 32=T U L 32%10+(T U L 32+carry (T U L) (L-33))%10 := by
    simpa only [R,tl32,Nat.add_zero] using row_ng (T U L) L 32 hT h32L hcT
  have eq : Q U L 32=(R U L 32+1)%10+(R U L 32+carry (R U L) (L-33))%10 := by
    simpa only [Q,rl32] using row_ng (R U L) L 32 hR h32L hcR
  have rows := scalar_rows _ _ _ _ _ _ _ (hU.2.2.1 32 h32L) ub33 tb33 rb33 uh th rh et er eq
    f31.1 f31.2.1 f31.2.2.1 f31.2.2.2.1
  have uchoices := six_or_nine _ _ _ _ _ _ _ rows lower32
  have ab31 := row_bit A V (V-31) hA (Nat.sub_le V 31)
  have ad33 := row_bit A V (V-33) hA (Nat.sub_le V 33)
  have ac := row_high A V 31 hA h31A
  rw [a31] at ac
  have ah32 := row_high A V 32 hA h32A
  have epA := row_grow A V 31 hA h32A hGrowA
  rw [hAP 32 (by omega),a31,al32] at epA
  have ap := base9_ports (A 32) (carry A (V-31)) (carry A (V-32)) (carry A (V-33)) (P 32)
    (hA.2.2.1 32 h32A) ab31 ad33 ah32 ac epA
  have al33raw : carry A 33=(A 32+carry A (V-31))/10 := by rw [row_low A 32,al32]
  have data : carry A 33=carry A (V-32) ∧
      ((U 32=6 ∧ P 32=9 ∧ A 32=9*carry A (V-32) ∧ carry P (W-32)=0) ∨
       (U 32=9 ∧ P 32=11 ∧ A 32=2+9*carry A (V-32) ∧ carry P (W-32)=1)) := by
    rcases uchoices with u6 | u9
    · obtain ⟨p9,ph0⟩ := pports.1 u6
      obtain ⟨ae,al⟩ := ap.2.1 p9
      exact ⟨al33raw.trans al,Or.inl ⟨u6,p9,ae,ph0⟩⟩
    · rcases pports.2 u9 with h | h
      · exact False.elim (ap.1 h.1)
      · obtain ⟨ae,al⟩ := ap.2.2 h.1
        exact ⟨al33raw.trans al,Or.inr ⟨u9,h.1,ae,h.2⟩⟩
  have h33A := matched_successor_interior A V 32 h32A hA0 hGrowA data.1
  have v34 : 34≤V := h33A
  have l36 : 36≤L := by omega
  have nextLower : U 32=6 → 9≤U 33 := by
    intro u6
    obtain ⟨p9,ph0⟩ := pports.1 u6
    exact growing_nine_low_one_lower P U W 32 hP h33W hGrowP hPU p9 pl32 ph0
  have bad : ¬(U 32=6 ∧ carry U (L-33)=0 ∧ carry (R U L) (L-33)=0) := by
    rintro ⟨u6,hu0,hr0⟩
    have unext := nextLower u6
    have rs := rows
    rw [u6] at rs
    have tlarge := six_t_large _ _ _ _ _ _ rs
    have ul33 : carry U 33=0 := by rw [row_low U 32,u6,ul32]
    have tbound := hT.2.2.1 32 h32L
    have tl33 : carry (T U L) 33=1 := by
      rw [row_low (T U L) 32,tl32,Nat.add_zero]
      omega
    have ab := row_bit U L (L-34) hU (Nat.sub_le L 34)
    have bb := row_bit (T U L) L (L-34) hT (Nat.sub_le L 34)
    have un : (U 33+carry U (L-34))/10=0 := by
      simpa only [hu0] using (row_high U L 33 hU h33L).symm
    have rn : (R U L 33+carry (R U L) (L-34))/10=0 := by
      simpa only [hr0] using (row_high (R U L) L 33 hR h33L).symm
    have te : T U L 33=U 33%10+(U 33+carry U (L-34))%10 := by
      simpa only [T,ul33,Nat.add_zero] using row_ng U L 33 hU h33L hcU
    have re : R U L 33=(T U L 33+1)%10+(T U L 33+carry (T U L) (L-34))%10 := by
      simpa only [R,tl33] using row_ng (T U L) L 33 hT h33L hcT
    exact zero_outer_impossible _ _ _ _ _ _ unext ab bb un rn te re
  have p6 : U 32=6 → P 32=9 := fun u6 => (pports.1 u6).1
  have p9 : U 32=9 → P 32=11 := by
    intro u9
    rcases pports.2 u9 with h | h
    · exact False.elim (ap.1 h.1)
    · exact h.1
  have reduced := reduced_rows _ _ _ _ _ _ _ _ rows lower32 p6 p9 bad
  exact ⟨v34,l36,data.1,reduced,data.2,nextLower,f31.2.2.2.2⟩
'''.replace('CALL',call)
s=prefix+head+concl+proof+'\n#print axioms '+name+'\nend P196.Research.'+m+'\n';P.joinpath(m+'.lean').write_text(s)
h=head+concl;ah=h.replace('theorem '+name,'theorem audit_'+name,1).replace('∈ SixteenRows4','∈ '+lst)
args=' '.join(x.group(1) for x in re.finditer(r'\(([A-Za-z][A-Za-z0-9_]*(?: [A-Za-z][A-Za-z0-9_]*)*)\s*:',head))
a='import '+m+'\nnamespace P196.Research.'+m+'Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nset_option autoImplicit false\nset_option Elab.async false\n'+ah+' :=\n  P196.Research.'+m+'.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.'+m+'Audit\n';P.joinpath(m+'Audit.lean').write_text(a)
runner=Path('/workspace/scratch/audit-seventeen-one-u26-one-complementary-seven32-0001/verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneComplementarySeven32'","module = '"+m+"'")
P.joinpath('verify_three_stages.py').write_text(runner)
P.joinpath('PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':h,'complete_literal_audit_header':ah},indent=2)+'\n')
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'Exact50 SAME-history hypotheses and U28=12/U29=9/U31=9/P31=16. Four correlated rows32; the three q32=13/14/15 rows are excluded by SAME P32=9 and the next U/T/R equations. Matched ancestor frames and finite-width bounds retained.','whole_branch_exclusion':False,'originals':0,'prior_stages_repeated':0},indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode()),'rows':rows}))
