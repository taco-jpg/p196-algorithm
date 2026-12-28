import OneTenEightSeventeenNinePhase

namespace P196.Research.EightSeventeenExitPorts
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenNinePhase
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

def ExitRows (u t r q a b c : Nat) : Prop :=
  (u=10 ∧ t=a ∧ r=1+2*a+b ∧ q=3+4*a+2*b+c) ∨
  (u=11 ∧ t=2+a ∧ r=5+2*a+b ∧ q=11+4*a+2*b+c) ∨
  (u=12 ∧ t=4 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=0 ∧ c=0) ∨
  (u=14 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=1 ∧ b=0 ∧ c=0)

private theorem triple_exit_rows (u t r q a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hu : u≤18) (hne : u≠9)
    (ehU : (u+a)/10=1) (ehT : (t+b)/10=0) (ehR : (r+c)/10=0)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10) :
    10≤u ∧ u≤14 ∧ ExitRows u t r q a b c := by
  have lower : 10≤u := by omega
  have umod : u%10=u-10 := by omega
  have uamod : (u+a)%10=u+a-10 := by omega
  rw [umod,uamod] at et
  have upper : u≤14 := by omega
  have choices : u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 := by omega
  refine ⟨lower,upper,?_⟩
  rcases choices with u10 | u11 | u12 | u13 | u14
  · have tv : t=a := by omega
    have ts : t+1<10 := by omega
    have tb : t+b<10 := by omega
    rw [Nat.mod_eq_of_lt ts,Nat.mod_eq_of_lt tb] at er
    have rv : r=1+2*a+b := by omega
    have rs : r+1<10 := by omega
    have rc : r+c<10 := by omega
    rw [Nat.mod_eq_of_lt rs,Nat.mod_eq_of_lt rc] at eq
    exact Or.inl ⟨u10,tv,rv,by omega⟩
  · have tv : t=2+a := by omega
    have ts : t+1<10 := by omega
    have tb : t+b<10 := by omega
    rw [Nat.mod_eq_of_lt ts,Nat.mod_eq_of_lt tb] at er
    have rv : r=5+2*a+b := by omega
    have rs : r+1<10 := by omega
    have rc : r+c<10 := by omega
    rw [Nat.mod_eq_of_lt rs,Nat.mod_eq_of_lt rc] at eq
    exact Or.inr (Or.inl ⟨u11,tv,rv,by omega⟩)
  · have tv : t=4+a := by omega
    have ts : t+1<10 := by omega
    have tb : t+b<10 := by omega
    rw [Nat.mod_eq_of_lt ts,Nat.mod_eq_of_lt tb] at er
    have av : a=0 := by omega
    have bv : b=0 := by omega
    have cv : c=0 := by omega
    have t4 : t=4 := by omega
    have r9 : r=9 := by omega
    have q9 : q=9 := by simpa only [r9,cv,Nat.reduceAdd,Nat.reduceMod] using eq
    exact Or.inr (Or.inr (Or.inl ⟨u12,t4,r9,q9,av,bv,cv⟩))
  · have ts : t+1<10 := by omega
    have tb : t+b<10 := by omega
    rw [Nat.mod_eq_of_lt ts,Nat.mod_eq_of_lt tb] at er
    omega
  · have tv : t=8+a := by omega
    have av : a=1 := by
      by_cases a0 : a=0
      · have t8 : t=8 := by omega
        have tb : t+b<10 := by omega
        rw [Nat.mod_eq_of_lt tb] at er
        simp only [t8,Nat.reduceAdd,Nat.reduceMod] at er
        omega
      · omega
    have t9 : t=9 := by omega
    have bv : b=0 := by omega
    have r9 : r=9 := by simpa only [t9,bv,Nat.reduceAdd,Nat.reduceMod] using er
    have cv : c=0 := by omega
    have q9 : q=9 := by simpa only [r9,cv,Nat.reduceAdd,Nat.reduceMod] using eq
    exact Or.inr (Or.inr (Or.inr ⟨u14,t9,r9,q9,av,bv,cv⟩))

private theorem predecessor_exit_ports (p z low back after u : Nat)
    (hp : p=8 ∨ p=17) (hz : z≤18) (hb : back≤1) (ha : after≤1)
    (hl : low=p/10) (eh : back=(z+after)/10)
    (emit : u=(z+low)%10+(p+back)%10)
    (lower : 10≤u) (upper : u≤14) :
    (z+8=u ∧ back=0 ∧ (z+low)/10=0) ∨
    (z=u+1 ∧ back=1 ∧ (z+low)/10=1) := by
  have bits : back=0 ∨ back=1 := by omega
  rcases hp with rfl | rfl <;> rcases bits with rfl | rfl
  · have low0 : low=0 := by omega
    have small : z<10 := by omega
    simp only [low0,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] at emit
    rw [Nat.mod_eq_of_lt small] at emit
    exact Or.inl ⟨by omega,rfl,by omega⟩
  · have low0 : low=0 := by omega
    have enough : 10≤z := by
      by_cases z9 : z=9
      · simp only [z9,low0,Nat.reduceAdd,Nat.reduceMod] at emit
        omega
      · omega
    have zmod : z%10=z-10 := by omega
    simp only [low0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,zmod] at emit
    exact Or.inr ⟨by omega,rfl,by omega⟩
  · have low1 : low=1 := by omega
    have small : z+1<10 := by
      by_cases z9 : z=9
      · simp only [z9,low1,Nat.reduceAdd,Nat.reduceMod] at emit
        omega
      · omega
    simp only [low1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] at emit
    rw [Nat.mod_eq_of_lt small] at emit
    exact Or.inl ⟨by omega,rfl,by omega⟩
  · have low1 : low=1 := by omega
    have enough : 10≤z+1 := by omega
    have zmod : (z+1)%10=z+1-10 := by omega
    simp only [low1,Nat.reduceAdd,Nat.reduceMod,zmod] at emit
    exact Or.inr ⟨by omega,rfl,by omega⟩

private theorem nonhead_has_room (P : Nat → Nat) (W k : Nat)
    (hP : Admissible W P) (hk : k<W) (head : P 0=10) (nonhead : P k≠10) :
    k+1<W := by
  by_cases room : k+1<W
  · exact room
  · have index : W-1-k=0 := by omega
    have reflected := hP.2.2.2.1 k hk
    rw [index,head] at reflected
    exact False.elim (nonhead reflected)

theorem same_eight_seventeen_non_nine_exit_ports
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hBoundary : NineBoundary P U W L i)
    (hPhaseB : P i=8 ∨ P i=17) (notNine : U (i+1)≠9) :
    i+2<W ∧
    (U (i+1)=10 ∨ U (i+1)=11 ∨ U (i+1)=12 ∨ U (i+1)=14) ∧
    ((P (i+1)+8=U (i+1) ∧ carry P (W-(i+1))=0 ∧ carry P (i+2)=0) ∨
     (P (i+1)=U (i+1)+1 ∧ carry P (W-(i+1))=1 ∧ carry P (i+2)=1)) ∧
    carry U (L-(i+2))≤1 ∧
    carry (nextColumns U L) (L-(i+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))≤1 ∧
    ExitRows (U (i+1)) (nextColumns U L (i+1))
      (nextColumns (nextColumns U L) L (i+1))
      (nextColumns (nextColumns (nextColumns U L) L) L (i+1))
      (carry U (L-(i+2))) (carry (nextColumns U L) (L-(i+2)))
      (carry (nextColumns (nextColumns U L) L) (L-(i+2))) ∧
    carry U (i+2)=1 ∧
    carry (nextColumns U L) (i+2)=(nextColumns U L (i+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (i+2)=
      (nextColumns (nextColumns U L) L (i+1)+1)/10 := by
  obtain ⟨room,_phase,pl,_ph,ul,tl,rl,uh,th,rh⟩ := hBoundary
  have hiL : i+1<L := by omega
  have aBit := row_bit U L (L-(i+2)) hU (Nat.sub_le _ _)
  have bBit := row_bit (nextColumns U L) L (L-(i+2)) hT (Nat.sub_le _ _)
  have cBit := row_bit (nextColumns (nextColumns U L) L) L (L-(i+2)) hR (Nat.sub_le _ _)
  have highU := row_high U L (i+1) hU hiL
  have highT := row_high (nextColumns U L) L (i+1) hT hiL
  have highR := row_high (nextColumns (nextColumns U L) L) L (i+1) hR hiL
  simp only [Nat.add_assoc,Nat.reduceAdd,uh] at highU
  simp only [Nat.add_assoc,Nat.reduceAdd,th] at highT
  simp only [Nat.add_assoc,Nat.reduceAdd,rh] at highR
  have emitT := row_ng U L (i+1) hU hiL hcU
  have emitR := row_ng (nextColumns U L) L (i+1) hT hiL hcT
  have emitQ := row_ng (nextColumns (nextColumns U L) L) L (i+1) hR hiL hcR
  simp only [Nat.add_assoc,Nat.reduceAdd,ul,Nat.add_zero] at emitT
  simp only [Nat.add_assoc,Nat.reduceAdd,tl] at emitR
  simp only [Nat.add_assoc,Nat.reduceAdd,rl] at emitQ
  have rows := triple_exit_rows (U (i+1)) (nextColumns U L (i+1))
    (nextColumns (nextColumns U L) L (i+1))
    (nextColumns (nextColumns (nextColumns U L) L) L (i+1))
    (carry U (L-(i+2))) (carry (nextColumns U L) (L-(i+2)))
    (carry (nextColumns (nextColumns U L) L) (L-(i+2)))
    aBit bBit cBit (hU.2.2.1 (i+1) hiL) notNine
    highU.symm highT.symm highR.symm emitT emitR emitQ
  have backBit := row_bit P W (W-(i+1)) hP (Nat.sub_le _ _)
  have afterBit := row_bit P W (W-(i+2)) hP (Nat.sub_le _ _)
  have highP := row_high P W (i+1) hP room
  simp only [Nat.add_assoc,Nat.reduceAdd] at highP
  have emitU := row_grow P W i hP room hGrowP
  rw [hPU (i+1) (by omega)] at emitU
  have ports := predecessor_exit_ports (P i) (P (i+1)) (carry P (i+1))
    (carry P (W-(i+1))) (carry P (W-(i+2))) (U (i+1))
    hPhaseB (hP.2.2.1 (i+1) room) backBit afterBit pl highP emitU rows.1 rows.2.1
  have lowP := row_low P (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at lowP
  have nextPorts :
      (P (i+1)+8=U (i+1) ∧ carry P (W-(i+1))=0 ∧ carry P (i+2)=0) ∨
      (P (i+1)=U (i+1)+1 ∧ carry P (W-(i+1))=1 ∧ carry P (i+2)=1) := by
    rcases ports with low | high
    · exact Or.inl ⟨low.1,low.2.1,lowP.trans low.2.2⟩
    · exact Or.inr ⟨high.1,high.2.1,lowP.trans high.2.2⟩
  have nonhead : P (i+1)≠10 := by
    rcases nextPorts with low | high
    · have small := low.1
      have bound := rows.2.1
      omega
    · have large := high.1
      have bound := rows.1
      omega
  have strictRoom := nonhead_has_room P W (i+1) hP room hP0 nonhead
  have values : U (i+1)=10 ∨ U (i+1)=11 ∨ U (i+1)=12 ∨ U (i+1)=14 := by
    rcases rows.2.2 with ten | eleven | twelve | fourteen
    · exact Or.inl ten.1
    · exact Or.inr (Or.inl eleven.1)
    · exact Or.inr (Or.inr (Or.inl twelve.1))
    · exact Or.inr (Or.inr (Or.inr fourteen.1))
  have lowU := row_low U (i+1)
  have lowT := row_low (nextColumns U L) (i+1)
  have lowR := row_low (nextColumns (nextColumns U L) L) (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd,ul,Nat.add_zero] at lowU
  simp only [Nat.add_assoc,Nat.reduceAdd,tl] at lowT
  simp only [Nat.add_assoc,Nat.reduceAdd,rl] at lowR
  have uCarry : carry U (i+2)=1 := by
    have lower := rows.1
    have upper := rows.2.1
    omega
  exact ⟨strictRoom,values,nextPorts,aBit,bBit,cBit,rows.2.2,uCarry,lowT,lowR⟩

#print axioms same_eight_seventeen_non_nine_exit_ports
end P196.Research.EightSeventeenExitPorts
