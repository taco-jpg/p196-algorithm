import P196.Foundations.LychrelDigitSums

namespace P196.Research.OneTenLow011High100NextPorts
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private theorem one_ten_upper (p z low back u : Nat)
    (hp : p=1 ∨ p=10) (hb : back≤1)
    (e : u=(z+low)%10+(p+back)%10) : u≤11 := by
  have digit : (z+low)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  rcases hp with p1 | p10
  · have small : p+back<10 := by omega
    rw [Nat.mod_eq_of_lt small] at e
    omega
  · have modulo : (p+back)%10=back := by omega
    rw [modulo] at e
    omega

private theorem one_ten_ports (p z low back next u : Nat)
    (hp : p=1 ∨ p=10) (hz : z≤18) (hb : back≤1) (hn : next≤1)
    (hl : low=p/10) (eh : back=(z+next)/10)
    (e : u=(z+low)%10+(p+back)%10) (hu0 : 9≤u) (hu1 : u≤11) :
    (u=9 ∧ ((z=8 ∧ back=0) ∨ (z=17 ∧ back=1))) ∨
    (u=10 ∧ ((p=1 ∧ z=9 ∧ back=0 ∧ next=0) ∨ (z=18 ∧ back=1))) ∨
    (u=11 ∧ p=1 ∧ z=9 ∧ back=1 ∧ next=1) := by
  have bc : back=0 ∨ back=1 := by omega
  rcases hp with rfl | rfl <;> rcases bc with rfl | rfl
  · have low0 : low=0 := by omega
    have small : z<10 := by omega
    simp only [low0,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] at e
    rw [Nat.mod_eq_of_lt small] at e
    by_cases u9 : u=9
    · exact Or.inl ⟨u9,Or.inl ⟨by omega,rfl⟩⟩
    · exact Or.inr (Or.inl ⟨by omega,Or.inl ⟨rfl,by omega,rfl,by omega⟩⟩)
  · have low0 : low=0 := by omega
    simp only [low0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at e
    by_cases z9 : z=9
    · have u11 : u=11 := by
        simpa only [z9,Nat.reduceMod,Nat.reduceAdd] using e
      exact Or.inr (Or.inr ⟨u11,rfl,z9,rfl,by omega⟩)
    · have z10 : 10≤z := by omega
      have zmod : z%10=z-10 := by
        rw [Nat.mod_eq_sub_mod z10,Nat.mod_eq_of_lt (by omega : z-10<10)]
      rw [zmod] at e
      by_cases u9 : u=9
      · exact Or.inl ⟨u9,Or.inr ⟨by omega,rfl⟩⟩
      · exact Or.inr (Or.inl ⟨by omega,Or.inr ⟨by omega,rfl⟩⟩)
  · have low1 : low=1 := by omega
    simp only [low1,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at e
    by_cases z9 : z=9
    · have u0 : u=0 := by
        simpa only [z9,Nat.reduceAdd,Nat.reduceMod] using e
      omega
    · have small : z+1<10 := by omega
      rw [Nat.mod_eq_of_lt small] at e
      exact Or.inl ⟨by omega,Or.inl ⟨by omega,rfl⟩⟩
  · have low1 : low=1 := by omega
    simp only [low1,Nat.reduceAdd,Nat.reduceMod] at e
    by_cases z9 : z=9
    · have u1 : u=1 := by
        simpa only [z9,Nat.reduceAdd,Nat.reduceMod] using e
      omega
    · have z10 : 10≤z+1 := by omega
      have zmod : (z+1)%10=z+1-10 := by
        rw [Nat.mod_eq_sub_mod z10,Nat.mod_eq_of_lt (by omega : z+1-10<10)]
      rw [zmod] at e
      by_cases u9 : u=9
      · exact Or.inl ⟨u9,Or.inr ⟨by omega,rfl⟩⟩
      · exact Or.inr (Or.inl ⟨by omega,Or.inr ⟨by omega,rfl⟩⟩)

private theorem triple_ports (u t r q a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hu : u≤11)
    (ehU : (u+a)/10=1) (ehT : (t+b)/10=0) (ehR : (r+c)/10=0)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10) :
    (u=9 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=1 ∧ b=0 ∧ c=0) ∨
    (u=10 ∧ t=a ∧ r=1+2*a+b ∧ q=3+4*a+2*b+c) ∨
    (u=11 ∧ t=2+a ∧ r=5+2*a+b ∧ q=11+4*a+2*b+c) := by
  have casesU : u=9 ∨ u=10 ∨ u=11 := by omega
  rcases casesU with u9 | u10 | u11
  · have a1 : a=1 := by omega
    have t9 : t=9 := by simpa only [u9,a1,Nat.reduceAdd,Nat.reduceMod] using et
    have b0 : b=0 := by omega
    have r9 : r=9 := by simpa only [t9,b0,Nat.reduceAdd,Nat.reduceMod] using er
    have c0 : c=0 := by omega
    have q9 : q=9 := by simpa only [r9,c0,Nat.reduceAdd,Nat.reduceMod] using eq
    exact Or.inl ⟨u9,t9,r9,q9,a1,b0,c0⟩
  · have amod : (10+a)%10=a := by omega
    have tval : t=a := by simpa only [u10,Nat.reduceMod,amod,Nat.zero_add] using et
    have t1small : t+1<10 := by omega
    have tbsmall : t+b<10 := by omega
    rw [Nat.mod_eq_of_lt t1small,Nat.mod_eq_of_lt tbsmall] at er
    have rval : r=1+2*a+b := by omega
    have r1small : r+1<10 := by omega
    have rcsmall : r+c<10 := by omega
    rw [Nat.mod_eq_of_lt r1small,Nat.mod_eq_of_lt rcsmall] at eq
    exact Or.inr (Or.inl ⟨u10,tval,rval,by omega⟩)
  · have amod : (11+a)%10=1+a := by omega
    have tval : t=2+a := by
      simp only [u11,Nat.reduceMod,amod] at et
      omega
    have t1small : t+1<10 := by omega
    have tbsmall : t+b<10 := by omega
    rw [Nat.mod_eq_of_lt t1small,Nat.mod_eq_of_lt tbsmall] at er
    have rval : r=5+2*a+b := by omega
    have r1small : r+1<10 := by omega
    have rcsmall : r+c<10 := by omega
    rw [Nat.mod_eq_of_lt r1small,Nat.mod_eq_of_lt rcsmall] at eq
    exact Or.inr (Or.inr ⟨u11,tval,rval,by omega⟩)

private theorem room_after_nonhead (P : Nat → Nat) (W j : Nat)
    (hP : Admissible W P) (hj : j<W) (hhead : P 0=10) (hne : P j≠10) :
    j+1<W := by
  by_cases room : j+1<W
  · exact room
  · have terminal : W=j+1 := by omega
    have reflection := hP.2.2.2.1 j hj
    have index : W-1-j=0 := by omega
    rw [index,hhead] at reflection
    exact False.elim (hne reflection)

theorem same_one_ten_low011_high100_next_ports
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hi : i+1<W) (hPi : P i=1 ∨ P i=10)
    (hPl : carry P (i+1)=P i/10)
    (hUl : carry U (i+1)=0)
    (hTl : carry (nextColumns U L) (i+1)=1)
    (hRl : carry (nextColumns (nextColumns U L) L) (i+1)=1)
    (hUh : carry U (L-(i+1))=1)
    (hTh : carry (nextColumns U L) (L-(i+1))=0)
    (hRh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=0) :
    i+2<W ∧ 9≤U (i+1) ∧ U (i+1)≤11 ∧
    carry U (L-(i+2))≤1 ∧ carry (nextColumns U L) (L-(i+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))≤1 ∧
    ((U (i+1)=9 ∧ nextColumns U L (i+1)=9 ∧
       nextColumns (nextColumns U L) L (i+1)=9 ∧
       nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 ∧
       carry U (L-(i+2))=1 ∧ carry (nextColumns U L) (L-(i+2))=0 ∧
       carry (nextColumns (nextColumns U L) L) (L-(i+2))=0) ∨
     (U (i+1)=10 ∧ nextColumns U L (i+1)=carry U (L-(i+2)) ∧
       nextColumns (nextColumns U L) L (i+1)=
         1+2*carry U (L-(i+2))+carry (nextColumns U L) (L-(i+2)) ∧
       nextColumns (nextColumns (nextColumns U L) L) L (i+1)=
         3+4*carry U (L-(i+2))+2*carry (nextColumns U L) (L-(i+2))+
           carry (nextColumns (nextColumns U L) L) (L-(i+2))) ∨
     (U (i+1)=11 ∧ nextColumns U L (i+1)=2+carry U (L-(i+2)) ∧
       nextColumns (nextColumns U L) L (i+1)=
         5+2*carry U (L-(i+2))+carry (nextColumns U L) (L-(i+2)) ∧
       nextColumns (nextColumns (nextColumns U L) L) L (i+1)=
         11+4*carry U (L-(i+2))+2*carry (nextColumns U L) (L-(i+2))+
           carry (nextColumns (nextColumns U L) L) (L-(i+2)))) ∧
    ((U (i+1)=9 ∧
       ((P (i+1)=8 ∧ carry P (W-(i+1))=0) ∨
        (P (i+1)=17 ∧ carry P (W-(i+1))=1))) ∨
     (U (i+1)=10 ∧
       ((P i=1 ∧ P (i+1)=9 ∧ carry P (W-(i+1))=0 ∧ carry P (W-(i+2))=0) ∨
        (P (i+1)=18 ∧ carry P (W-(i+1))=1))) ∨
     (U (i+1)=11 ∧ P i=1 ∧ P (i+1)=9 ∧
       carry P (W-(i+1))=1 ∧ carry P (W-(i+2))=1)) ∧
    carry U (i+2)=U (i+1)/10 ∧
    carry (nextColumns U L) (i+2)=(nextColumns U L (i+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (i+2)=
      (nextColumns (nextColumns U L) L (i+1)+1)/10 ∧
    carry P (i+2)=(P (i+1)+P i/10)/10 := by
  have hiL : i+1<L := by omega
  have ep := row_grow P W i hP hi hGrowP
  rw [hPU (i+1) (by omega)] at ep
  have pbit := row_bit P W (W-(i+1)) hP (Nat.sub_le _ _)
  have pnbit := row_bit P W (W-(i+2)) hP (Nat.sub_le _ _)
  have upper := one_ten_upper (P i) (P (i+1)) (carry P (i+1))
    (carry P (W-(i+1))) (U (i+1)) hPi pbit ep
  have ab := row_bit U L (L-(i+2)) hU (Nat.sub_le _ _)
  have bb := row_bit (nextColumns U L) L (L-(i+2)) hT (Nat.sub_le _ _)
  have cb := row_bit (nextColumns (nextColumns U L) L) L (L-(i+2)) hR (Nat.sub_le _ _)
  have uh := row_high U L (i+1) hU hiL
  have th := row_high (nextColumns U L) L (i+1) hT hiL
  have rh := row_high (nextColumns (nextColumns U L) L) L (i+1) hR hiL
  simp only [Nat.add_assoc,Nat.reduceAdd,hUh] at uh
  simp only [Nat.add_assoc,Nat.reduceAdd,hTh] at th
  simp only [Nat.add_assoc,Nat.reduceAdd,hRh] at rh
  have lower : 9≤U (i+1) := by omega
  have et := row_ng U L (i+1) hU hiL hcU
  have er := row_ng (nextColumns U L) L (i+1) hT hiL hcT
  have eq := row_ng (nextColumns (nextColumns U L) L) L (i+1) hR hiL hcR
  simp only [Nat.add_assoc,Nat.reduceAdd,hUl,Nat.add_zero] at et
  simp only [Nat.add_assoc,Nat.reduceAdd,hTl] at er
  simp only [Nat.add_assoc,Nat.reduceAdd,hRl] at eq
  have triples := triple_ports (U (i+1)) (nextColumns U L (i+1))
    (nextColumns (nextColumns U L) L (i+1))
    (nextColumns (nextColumns (nextColumns U L) L) L (i+1))
    (carry U (L-(i+2))) (carry (nextColumns U L) (L-(i+2)))
    (carry (nextColumns (nextColumns U L) L) (L-(i+2)))
    ab bb cb upper uh.symm th.symm rh.symm et er eq
  have ph := row_high P W (i+1) hP hi
  simp only [Nat.add_assoc,Nat.reduceAdd] at ph
  have ports := one_ten_ports (P i) (P (i+1)) (carry P (i+1))
    (carry P (W-(i+1))) (carry P (W-(i+2))) (U (i+1))
    hPi (hP.2.2.1 (i+1) hi) pbit pnbit hPl ph ep lower upper
  have notHead : P (i+1)≠10 := by
    intro p10
    rcases ports with ⟨_,⟨p8,_⟩|⟨p17,_⟩⟩ |
      ⟨_,⟨_,p9,_,_⟩|⟨p18,_⟩⟩ | ⟨_,_,p9,_,_⟩
    · cases (p8.symm.trans p10)
    · cases (p17.symm.trans p10)
    · cases (p9.symm.trans p10)
    · cases (p18.symm.trans p10)
    · cases (p9.symm.trans p10)
  have room : i+2<W := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using
      room_after_nonhead P W (i+1) hP hi hP0 notHead
  have ul := row_low U (i+1)
  have tl := row_low (nextColumns U L) (i+1)
  have rl := row_low (nextColumns (nextColumns U L) L) (i+1)
  have pl := row_low P (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd,hUl,Nat.add_zero] at ul
  simp only [Nat.add_assoc,Nat.reduceAdd,hTl] at tl
  simp only [Nat.add_assoc,Nat.reduceAdd,hRl] at rl
  simp only [Nat.add_assoc,Nat.reduceAdd,hPl] at pl
  exact ⟨room,lower,upper,ab,bb,cb,triples,ports,ul,tl,rl,pl⟩

#print axioms same_one_ten_low011_high100_next_ports

end P196.Research.OneTenLow011High100NextPorts
