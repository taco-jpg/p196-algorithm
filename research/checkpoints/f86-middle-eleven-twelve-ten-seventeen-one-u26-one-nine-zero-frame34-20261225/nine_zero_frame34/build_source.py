from pathlib import Path
import ast,json,re,hashlib
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneNineZeroFrame34';name='same_u26_one_nine_zero_frame34'
parent=Path('/workspace/scratch/audit-seventeen-one-u26-one-complementary-three-rows32-0001');old=(parent/'SeventeenOneU26OneComplementaryThreeRows32.lean').read_text();st=old.index('theorem same_u26_one_complementary_three_rows32\n');head=old[st:old.index(' :\n',st)+2].replace('same_u26_one_complementary_three_rows32',name)
header=head+'''
    U 28=12 → U 29=9 → U 31=9 → P 31=16 → U 32=6 → Q U L 32=9 → U 33=9 →
    36≤V ∧ 38≤L ∧ Q U L 33=1 ∧ P 33=9 ∧
    A 33=9+9*carry A (V-33) ∧ carry A 34=carry A (V-33) ∧
    P 34=9 ∧ A 34=9*carry A (V-34) ∧ carry A 35=carry A (V-34) ∧
    carry P 35=1 ∧ carry P (W-35)=0 ∧
    U 34=9 ∧ T U L 34=9 ∧ R U L 34=0 ∧ Q U L 34=0 ∧
    carry U 35=0 ∧ carry (T U L) 35=1 ∧ carry (R U L) 35=0 ∧
    carry U (L-35)=1 ∧ carry (T U L) (L-35)=1 ∧ carry (R U L) (L-35)=0 ∧
    carry (Q U L) 34=0 ∧ carry (Q U L) (L-34)=0 ∧
    nextColumns (Q U L) L 34=1 ∧ carry (nextColumns (Q U L) L) 34=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 34=0'''
call=re.search(r'same_u26_one_complementary_sixteen32 (A P U[^\n]+) u28 u29 u31 p31',old).group(1)
helpers=old[old.index('private theorem row_bit'):old.index('def ThreeRows32')]
root=Path('/workspace/scratch/root64-uniform-nine-phase-transitions/UniformNinePhaseTransitions.lean');rs=root.read_text();copied=rs[rs.index('private theorem base_nine_transfer_scalar'):rs.index('private theorem through_nine_transfer_scalar')]
prefix='''import SeventeenOneU26OneComplementaryThreeRows32
import ComplementaryFutureZeroTwoStep

namespace P196.Research.SeventeenOneU26OneNineZeroFrame34
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneComplementaryRows31
open P196.Research.SeventeenOneU26OneComplementaryThreeRows32
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryFutureZeroTwoStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''+helpers+copied+'''private theorem selected_six_nine (p t r a b c : Nat)
    (h : (p,6,t,r,9,a,b,c) ∈ ThreeRows32) :
    p=9 ∧ t=14 ∧ r=9 ∧ a=1 ∧ b=1 ∧ c=0 := by
  simpa [ThreeRows32,Prod.mk.injEq] using h

private theorem nine_high_one (a : Nat) (ha : a≤1) (hh : 1=(9+a)/10) : a=1 := by omega
private theorem nine_high_zero (a : Nat) (ha : a≤1) (hh : 0=(9+a)/10) : a=0 := by omega
private theorem sixteen_low (a : Nat) (ha : a≤1) : (16+a)/10=1 := by omega
private theorem bit_add_one_small (a : Nat) (ha : a≤1) : a+1<10 := by omega
private theorem bit_lt_ten (a : Nat) (ha : a≤1) : a<10 := by omega
private theorem small_pair_div (a b : Nat) (ha : a≤2) (hb : b≤1) : (a+b)/10=0 := by omega
private theorem one_or_two (q b : Nat) (hb : b≤1) (he : q=1+b) : q=1 ∨ q=2 := by omega
private theorem bound_not_one (q : Nat) (h : q≤1) (hn : q≠1) : q=0 := by omega
private theorem small_p (p b : Nat) (h : 0=(p+b)/10) : p≤9 := by omega
private theorem nine_port (p : Nat) (hp : p≤9) (he : 9=(p+1)%10+9) : p=9 := by omega

private theorem zero_nine_transfer (a low alpha beta delta : Nat)
    (h : CarryTransfer 0 a low alpha beta delta 9) : a=9+9*beta ∧ low=beta := by
  rcases h with h | h | h
  · exact ⟨by simpa only [Nat.add_zero] using h.1,h.2⟩
  · have hn := h.2.2.2.2.2
    omega
  · have hn := h.2.2.2.2.2
    omega

private theorem base_nine_small (a low alpha beta delta p : Nat)
    (ha : a≤18) (hd : delta≤1) (hb : beta=(a+delta)/10) (hp : p≤9)
    (ht : CarryTransfer 9 a low alpha beta delta p) :
    p=8 ∨ (p=9 ∧ a=9*beta ∧ low=beta) := by
  rcases ht with h | h | h
  · obtain ⟨he,hl⟩ := h
    have pc : p=9 := by omega
    exact Or.inr ⟨pc,by omega,hl⟩
  · have hn := h.2.2.2.2.2
    exact Or.inl (by omega)
  · have hn := h.2.2.2.2.2
    omega

private theorem finite_eighteen_r : ∀ (a b c : Fin 2),
    let t := 18%10+(18+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    (r+c.val)/10≠0 := by decide

private theorem eighteen_r_zero_impossible (t r a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (et : t=18%10+(18+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (rh : (r+c)/10=0) : False := by
  subst t r
  exact finite_eighteen_r ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ rh

'''
proof=''' := by
  intro u28 u29 u31 p31 u32 q32 u33
  obtain ⟨v34,l36,al33,rows,data,_nextLower,future32⟩ :=
    same_u26_one_complementary_three_rows32 CALL u28 u29 u31 p31
  have h33A : 33<V := Nat.lt_of_lt_of_le (by decide : 33<34) v34
  have h32W : 32<W := by omega
  have h33W : 33<W := by omega
  have h31L : 31<L := Nat.lt_of_lt_of_le (by decide : 31<36) l36
  have h33L : 33<L := Nat.lt_of_lt_of_le (by decide : 33<36) l36
  have h34L : 34<L := Nat.lt_of_lt_of_le (by decide : 34<36) l36
  have rs := rows
  rw [u32,q32] at rs
  obtain ⟨p32,t32,r32,uh33,th33,rh33⟩ := selected_six_nine _ _ _ _ _ _ rs
  have a32 : A 32=9*carry A (V-32) := by
    rcases data with h6 | h9
    · exact h6.2.2.1
    · exact False.elim ((by decide : ¬6=9) (u32.symm.trans h9.1))
  have ph32 : carry P (W-32)=0 := by
    rcases data with h6 | h9
    · exact h6.2.2.2
    · exact False.elim ((by decide : ¬6=9) (u32.symm.trans h9.1))
  obtain ⟨_,_,_,_,_,_,_,_,_,ul31,tl31,rl31,_,_,_,_,_,_,nine31⟩ :=
    same_u26_one_complementary_rows31 CALL u28 u29
  obtain ⟨t31,r31,_q31,_,_,_,_,_,_,_,_,_,_,_⟩ := nine31 u31
  have ul32 : carry U 32=1 := by rw [row_low U 31,u31,ul31]
  have tl32 : carry (T U L) 32=0 := by rw [row_low (T U L) 31,t31,tl31]
  have rl32 : carry (R U L) 32=1 := by rw [row_low (R U L) 31,r31,rl31]
  have ul33 : carry U 33=0 := by rw [row_low U 32,u32,ul32]
  have tl33 : carry (T U L) 33=1 := by rw [row_low (T U L) 32,t32,tl32]
  have rl33 : carry (R U L) 33=1 := by rw [row_low (R U L) 32,r32,rl32]
  have ub34 := row_bit U L (L-34) hU (Nat.sub_le L 34)
  have tb34 := row_bit (T U L) L (L-34) hT (Nat.sub_le L 34)
  have rb34 := row_bit (R U L) L (L-34) hR (Nat.sub_le L 34)
  have uh34 : carry U (L-34)=1 := by
    have he : 1=(9+carry U (L-34))/10 := by
      simpa only [uh33,u33] using row_high U L 33 hU h33L
    exact nine_high_one _ ub34 he
  have t33 : T U L 33=9 := by
    simpa only [T,u33,ul33,uh34] using row_ng U L 33 hU h33L hcU
  have th34 : carry (T U L) (L-34)=1 := by
    have he : 1=(9+carry (T U L) (L-34))/10 := by
      simpa only [th33,t33] using row_high (T U L) L 33 hT h33L
    exact nine_high_one _ tb34 he
  have r33 : R U L 33=0 := by
    simpa only [R,t33,tl33,th34] using row_ng (T U L) L 33 hT h33L hcT
  have eq33 : Q U L 33=1+carry (R U L) (L-34) := by
    have he := row_ng (R U L) L 33 hR h33L hcR
    simp only [r33,rl33,Nat.zero_add,Nat.reduceMod] at he
    rw [Nat.mod_eq_of_lt (bit_lt_ten _ rb34)] at he
    exact he
  have cases33 := one_or_two _ _ rb34 eq33
  have q33small : Q U L 33≤2 := by rcases cases33 with h | h <;> omega
  have qb34 := row_bit (Q U L) L (L-34) hQ (Nat.sub_le L 34)
  have qh33 : carry (Q U L) (L-33)=0 :=
    (row_high (Q U L) L 33 hQ h33L).trans (small_pair_div _ _ q33small qb34)
  have h32L : 32<L := Nat.lt_of_lt_of_le (by decide : 32<36) l36
  have qh32 : carry (Q U L) (L-32)=0 := by
    simpa only [q32,qh33] using row_high (Q U L) L 32 hQ h32L
  obtain ⟨ql32,qh32b,b32,bl32,cl32⟩ := future32 q32
  have bzero : carry (Q U L) (L-29)=0 := qh32b.symm.trans qh32
  have bn32 : nextColumns (Q U L) L 32=9 := by
    simpa only [bzero] using b32
  have cnlow32 : carry (nextColumns (nextColumns (Q U L) L) (L+1)) 32=1 := by
    simpa only [bzero] using cl32
  have future := future_zero_polarity_two_step (Q U L) L 32 hQ hB h34L hcQ hcB hcC hsmall
    q32 ql32 qh32 bn32 bl32 cnlow32
  have q33 : Q U L 33=1 := by
    rcases cases33 with h1 | h2
    · exact h1
    · exact False.elim (future.1 h2)
  have rh34 : carry (R U L) (L-34)=0 := by
    have he := q33.symm.trans eq33
    omega
  have pl32 : carry P 32=1 := by
    rw [row_low P 31,p31]
    exact sixteen_low _ (row_bit P W 31 hP (by omega))
  have pl33 : carry P 33=1 := by rw [row_low P 32,p32,pl32]
  have ph33 : carry P (W-33)=0 := by
    have he : 0=(9+carry P (W-33))/10 := by
      simpa only [ph32,p32] using row_high P W 32 hP h32W
    exact nine_high_zero _ (row_bit P W (W-33) hP (Nat.sub_le _ _)) he
  have php33 : 0=(P 33+carry P (W-34))/10 := by
    simpa only [ph33] using row_high P W 33 hP h33W
  have ep33 : 9=(P 33+1)%10+9 := by
    have he := row_grow P W 32 hP h33W hGrowP
    rw [hPU 33 (by omega),u33,p32,pl33,ph33] at he
    exact he
  have p33 : P 33=9 := nine_port _ (small_p _ _ php33) ep33
  have mat32 : Matched A V 32 0 := ⟨by simpa only [Nat.zero_add] using a32,al33⟩
  have tr32 := same_matched_ancestor_transfer A P V 32 0 hA h33A hGrowA hAP (by decide) mat32
  rw [p33] at tr32
  obtain ⟨a33,al34⟩ := zero_nine_transfer _ _ _ _ _ tr32
  have h34A := matched_successor_interior A V 33 h33A hA0 hGrowA al34
  have h34W : 34<W := by omega
  have pl34 : carry P 34=1 := by rw [row_low P 33,p33,pl33]
  have ph34 : carry P (W-34)=0 := by
    have he : 0=(9+carry P (W-34))/10 := by
      simpa only [p33,ph33] using row_high P W 33 hP h33W
    exact nine_high_zero _ (row_bit P W (W-34) hP (Nat.sub_le _ _)) he
  have php34 : 0=(P 34+carry P (W-35))/10 := by
    simpa only [ph34] using row_high P W 34 hP h34W
  have ep34 : U 34=(P 34+1)%10+9 := by
    have he := row_grow P W 33 hP h34W hGrowP
    rw [hPU 34 (by omega),p33,pl34,ph34] at he
    exact he
  have ab34 := row_high A V 34 hA h34A
  have ac33 : carry A (V-33)=(9+9*carry A (V-33)+carry A (V-34))/10 := by
    simpa only [a33] using row_high A V 33 hA h33A
  have ae34 : P 34=(A 34+carry A (V-33))%10+
      (9+9*carry A (V-33)+carry A (V-34))%10 := by
    have he := row_grow A V 33 hA h34A hGrowA
    rw [hAP 34 (by omega),al34,a33] at he
    exact he
  have tr34 := base_nine_transfer_scalar (A 34) (carry A (V-33)) (carry A (V-34))
    (carry A (V-35)) (P 34) (hA.2.2.1 34 h34A)
    (row_bit A V (V-33) hA (Nat.sub_le _ _)) (row_bit A V (V-35) hA (Nat.sub_le _ _))
    ac33 ab34 ae34
  have lowA35 : carry A 35=(A 34+carry A (V-33))/10 := by
    rw [row_low A 34,al34]
  rw [←lowA35] at tr34
  have pc := base_nine_small (A 34) (carry A 35) (carry A (V-33)) (carry A (V-34))
    (carry A (V-35)) (P 34) (hA.2.2.1 34 h34A)
    (row_bit A V (V-35) hA (Nat.sub_le _ _)) ab34 (small_p _ _ php34) tr34
  have ul34 : carry U 34=0 := by rw [row_low U 33,u33,ul33]
  have tl34 : carry (T U L) 34=1 := by rw [row_low (T U L) 33,t33,tl33]
  have rl34 : carry (R U L) 34=0 := by rw [row_low (R U L) 33,r33,rl33]
  have ub35 := row_bit U L (L-35) hU (Nat.sub_le _ _)
  have tb35 := row_bit (T U L) L (L-35) hT (Nat.sub_le _ _)
  have rb35 := row_bit (R U L) L (L-35) hR (Nat.sub_le _ _)
  have normal : P 34=9 ∧ A 34=9*carry A (V-34) ∧ carry A 35=carry A (V-34) := by
    rcases pc with p8 | p9
    · have u18 : U 34=18 := by simpa only [p8] using ep34
      have et : T U L 34=18%10+(18+carry U (L-35))%10 := by
        simpa only [T,u18,ul34,Nat.add_zero] using row_ng U L 34 hU h34L hcU
      have er : R U L 34=(T U L 34+1)%10+(T U L 34+carry (T U L) (L-35))%10 := by
        simpa only [R,tl34] using row_ng (T U L) L 34 hT h34L hcT
      have rh : (R U L 34+carry (R U L) (L-35))/10=0 := by
        simpa only [rh34] using (row_high (R U L) L 34 hR h34L).symm
      exact False.elim (eighteen_r_zero_impossible _ _ _ _ _ ub35 tb35 rb35 et er rh)
    · exact p9
  obtain ⟨p34,a34,al35⟩ := normal
  have h35A := matched_successor_interior A V 34 h34A hA0 hGrowA al35
  have v36 : 36≤V := h35A
  have l38 : 38≤L := by omega
  have u34 : U 34=9 := by simpa only [p34] using ep34
  have uh35 : carry U (L-35)=1 := by
    have he : 1=(9+carry U (L-35))/10 := by
      simpa only [u34,uh34] using row_high U L 34 hU h34L
    exact nine_high_one _ ub35 he
  have t34 : T U L 34=9 := by
    simpa only [T,u34,ul34,uh35] using row_ng U L 34 hU h34L hcU
  have th35 : carry (T U L) (L-35)=1 := by
    have he : 1=(9+carry (T U L) (L-35))/10 := by
      simpa only [t34,th34] using row_high (T U L) L 34 hT h34L
    exact nine_high_one _ tb35 he
  have r34 : R U L 34=0 := by
    simpa only [R,t34,tl34,th35] using row_ng (T U L) L 34 hT h34L hcT
  have eq34 : Q U L 34=carry (R U L) (L-35) := by
    have he := row_ng (R U L) L 34 hR h34L hcR
    simp only [r34,rl34,Nat.zero_add,Nat.reduceMod] at he
    rw [Nat.mod_eq_of_lt (bit_lt_ten _ rb35)] at he
    exact he
  have q34 : Q U L 34=0 := bound_not_one _ (eq34.le.trans rb35) (future.2.1 q33)
  have rh35 : carry (R U L) (L-35)=0 := eq34.symm.trans q34
  have pl35 : carry P 35=1 := by rw [row_low P 34,p34,pl34]
  have ph35 : carry P (W-35)=0 := by
    have he : 0=(9+carry P (W-35))/10 := by
      simpa only [p34,ph34] using row_high P W 34 hP h34W
    exact nine_high_zero _ (row_bit P W (W-35) hP (Nat.sub_le _ _)) he
  have ul35 : carry U 35=0 := by rw [row_low U 34,u34,ul34]
  have tl35 : carry (T U L) 35=1 := by rw [row_low (T U L) 34,t34,tl34]
  have rl35 : carry (R U L) 35=0 := by rw [row_low (R U L) 34,r34,rl34]
  have ql33 : carry (Q U L) 33=1 := by rw [row_low (Q U L) 32,q32,ql32]
  have ql34 : carry (Q U L) 34=0 := by rw [row_low (Q U L) 33,q33,ql33]
  have qh34 : carry (Q U L) (L-34)=0 := by
    have he := row_high (Q U L) L 34 hQ h34L
    rw [q34,Nat.zero_add] at he
    exact he.trans (Nat.div_eq_of_lt (bit_lt_ten _ (row_bit (Q U L) L (L-35) hQ (Nat.sub_le _ _))))
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L+1)
  have bn33 : B 33=11 := by
    simpa only [B,q33,ql33,q32,qh33] using row_grow (Q U L) L 32 hQ h33L hcQ
  have bn34 : B 34=1 := by
    simpa only [B,q34,ql34,q33,qh34] using row_grow (Q U L) L 33 hQ h34L hcQ
  have bl33 : carry B 33=0 := by rw [row_low B 32,bn32,bl32]
  have bl34 : carry B 34=1 := by rw [row_low B 33,bn33,bl33]
  have bh34 : carry B ((L+1)-34)=0 := by
    have he := row_high B (L+1) 34 hB (Nat.lt.step h34L)
    rw [bn34] at he
    have bit := row_bit B (L+1) ((L+1)-35) hB (Nat.sub_le _ _)
    exact he.trans (Nat.div_eq_of_lt (by omega))
  have cn33 : C 33=2 := by
    simpa only [C,bn33,bl33,bh34] using row_ng B (L+1) 33 hB (Nat.lt.step h33L) hcB
  have cl33 : carry C 33=1 := by
    have cn32 : C 32=9 := by
      have he := row_high B (L+1) 33 hB (Nat.lt.step h33L)
      rw [bn33] at he
      have bit := row_bit B (L+1) ((L+1)-34) hB (Nat.sub_le _ _)
      have bh33 : carry B ((L+1)-33)=1 := by omega
      simpa only [C,bn32,bl32,bh33] using row_ng B (L+1) 32 hB (Nat.lt.step h32L) hcB
    rw [row_low C 32,cn32,cnlow32]
  have cl34 : carry C 34=0 := by rw [row_low C 33,cn33,cl33]
  exact ⟨v36,l38,q33,p33,a33,al34,p34,a34,al35,pl35,ph35,u34,t34,r34,q34,
    ul35,tl35,rl35,uh35,th35,rh35,ql34,qh34,bn34,bl34,cl34⟩
'''.replace('CALL',call)
s=prefix+header+proof+'\n#print axioms '+name+'\nend P196.Research.'+m+'\n';P.joinpath(m+'.lean').write_text(s)
args=' '.join(x.group(1) for x in re.finditer(r'\(([A-Za-z][A-Za-z0-9_]*(?: [A-Za-z][A-Za-z0-9_]*)*)\s*:',head));ah=header.replace('theorem '+name,'theorem audit_'+name,1)
a='import '+m+'\nnamespace P196.Research.'+m+'Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nset_option autoImplicit false\nset_option Elab.async false\n'+ah+' :=\n  P196.Research.'+m+'.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.'+m+'Audit\n';P.joinpath(m+'Audit.lean').write_text(a)
r=(parent/'verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneComplementaryThreeRows32'","module = '"+m+"'");deps={}
for n in ast.parse(r).body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='dependency_objects':deps=ast.literal_eval(n.value)
deps[str(parent/'SeventeenOneU26OneComplementaryThreeRows32.olean')]='1e83baccb5c419340fa426f3e1dba2289d938387806d27fd77bdca77de7bf1d2'
deps['/workspace/scratch/audit-complementary-future-zero-two-step-0001/ComplementaryFutureZeroTwoStep.olean']='1b1485219b8680faa9ff7d8138175b5cb0e384a5a78c63cd433db7d144ebfe2f'
r=re.sub(r'^dependency_objects = .*$', 'dependency_objects = '+repr(deps),r,flags=re.M);r=re.sub(r"^env\['LEAN_PATH'\] = .*$", "env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(sorted({str(Path(x).parent) for x in deps}))+", str(foundation_root), str(runtime/'lean4/lib/lean')])",r,flags=re.M);P.joinpath('verify_three_stages.py').write_text(r)
P.joinpath('PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':ah},indent=2)+'\n')
P.joinpath('CHECKED_PRIVATE_COPY.json').write_text(json.dumps({'schema':1,'supplier_source':str(root),'source_sha256':hashlib.sha256(root.read_bytes()).hexdigest(),'whole_private_span':copied,'copy_exact':True,'supplier_object':'e135c335b65541e869ee1b05a63698fb1f205b65aaae0e44b1336461c1ca62fc','supplier_stages_repeated':0},indent=2)+'\n')
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'SAME U26=1 history, selected P31=16,U32=6,Q32=9,U33=9. Derives Q33=1 and the actual zero-q frame at34 with P34=9,matched A34 base0,U/T/R/Q34=9/9/0/0,low010/reflected110,actual B34=1 and future lows1/0.','uniform_propagation':False,'whole_branch_exclusion':False,'originals':0,'prior_stages_repeated':0},indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode()),'dependencies':len(deps)}))
