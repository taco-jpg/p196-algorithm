import SeventeenOneU26OneEight37TwoRows39
import DoubleNineFutureReturnOne
namespace P196.Research.SeventeenOneU26OneReturn40Frame41
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneEight37TwoRows39
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.OneDoubleNineFutureStep
open P196.Research.DoubleNineFutureReturnOne
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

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

private def OneRows (g u t r a b c : Nat) : Prop :=
  (g=0 ∧ u=4 ∧ t=9 ∧ r=0 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (g=1 ∧ u=7 ∧ t=14 ∧ r=10 ∧ a=0 ∧ b=1 ∧ c=1)

private theorem finite_one_rows : ∀ (g a b c : Fin 2) (u : Fin 10),
    let t := u.val%10+(u.val+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    (u.val+a.val)/10=0 → (t+b.val)/10=1 → (r+c.val)/10=g.val →
    r%10+(r+c.val)%10=1 → OneRows g.val u.val t r a.val b.val c.val := by
  unfold OneRows
  dsimp only
  decide

private theorem one_rows (g u t r a b c : Nat)
    (hg : g≤1) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (eu : (u+a)/10=0) (et : (t+b)/10=1) (er : (r+c)/10=g)
    (ht : t=u%10+(u+a)%10) (hr : r=(t+1)%10+(t+b)%10)
    (hq : r%10+(r+c)%10=1) : OneRows g u t r a b c := by
  have hu : u<10 := by omega
  subst t r
  exact finite_one_rows ⟨g,Nat.lt_succ_of_le hg⟩ ⟨a,Nat.lt_succ_of_le ha⟩
    ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ ⟨u,hu⟩ eu et er hq

private theorem finite_p40 : ∀ (p : Fin 19) (d : Fin 2),
    (p.val%10+(4+(p.val+d.val)/10)%10=4 → p.val=0) ∧
    (p.val%10+(5+(p.val+d.val)/10)%10=7 → p.val=2 ∨ p.val=11) := by decide

private theorem p_zero_four (p d k : Nat) (hp : p≤18) (hd : d≤1)
    (hk : k=(p+d)/10) (he : 4=p%10+(4+k)%10) : p=0 := by
  have e : p%10+(4+(p+d)/10)%10=4 := by rw [←hk]; exact he.symm
  exact (finite_p40 ⟨p,Nat.lt_succ_of_le hp⟩ ⟨d,Nat.lt_succ_of_le hd⟩).1 e

private theorem p_two_eleven (p d k : Nat) (hp : p≤18) (hd : d≤1)
    (hk : k=(p+d)/10) (he : 7=p%10+(5+k)%10) : p=2 ∨ p=11 := by
  have e : p%10+(5+(p+d)/10)%10=7 := by rw [←hk]; exact he.symm
  exact (finite_p40 ⟨p,Nat.lt_succ_of_le hp⟩ ⟨d,Nat.lt_succ_of_le hd⟩).2 e

private theorem no_zero_two (a low alpha beta delta p : Nat)
    (ha : a≤18) (hb : alpha≤1) (hl : low=(a+alpha)/10)
    (h : CarryTransfer 2 a low alpha beta delta p) (hp : p=0) : False := by
  rcases h with ⟨he,heLow⟩ | h | h
  · omega
  · have e := h.2.2.2.2.2
    omega
  · have e := h.2.2.2.2.2
    omega

private theorem three_ports (a low alpha beta delta p : Nat)
    (ha : a≤18) (hb : alpha≤1) (hl : low=(a+alpha)/10)
    (h : CarryTransfer 3 a low alpha beta delta p) (hp : p=2 ∨ p=11) :
    (p=2 ∧ a=9 ∧ alpha=1 ∧ beta=0 ∧ delta=0 ∧ low=1) ∨
    (p=11 ∧ a=8+9*beta ∧ low=beta) := by
  rcases h with ⟨he,heLow⟩ | ⟨a9,a1,b0,d0,l1,pl⟩ | h
  · rcases hp with p2 | p11
    · omega
    · exact Or.inr ⟨p11,by omega,heLow⟩
  · exact Or.inl ⟨by omega,a9,a1,b0,d0,l1⟩
  · have e := h.2.2.2.2.2
    omega

private def TwoRows41 (u t r q a b c : Nat) : Prop :=
  (u=8 ∧ t=16 ∧ r=13 ∧ q=8 ∧ a=0 ∧ b=0 ∧ c=1) ∨
  (u=9 ∧ t=18 ∧ r=18 ∧ q=17 ∧ a=0 ∧ b=1 ∧ c=0)

private theorem finite_two41 : ∀ (u : Fin 10) (a b c : Fin 2),
    let t := u.val%10+(u.val+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    let q := (r+1)%10+(r+c.val)%10
    (u.val+a.val)/10=0 → (t+b.val)/10=1 → (r+c.val)/10=1 →
    (q=8 ∨ q=17) → TwoRows41 u.val t r q a.val b.val c.val := by
  unfold TwoRows41
  dsimp only
  decide

private theorem two41 (u t r q a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (eu : (u+a)/10=0) (et : (t+b)/10=1) (er : (r+c)/10=1)
    (ht : t=u%10+(u+a)%10) (hr : r=(t+1)%10+(t+b)%10)
    (hq : q=(r+1)%10+(r+c)%10) (qc : q=8 ∨ q=17) : TwoRows41 u t r q a b c := by
  have ub : u<10 := by omega
  subst t r q
  exact finite_two41 ⟨u,ub⟩ ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ eu et er qc

private theorem finite_p41 : ∀ (p : Fin 19) (d : Fin 2) (old : Fin 12),
    let u := (p.val+old.val/10)%10+(old.val+(p.val+d.val)/10)%10
    (old.val=2 ∨ old.val=11) → (u=8 ∨ u=9) →
    p.val=6 ∨ p.val=7 ∨ p.val=15 ∨ p.val=16 := by decide

private theorem p41_support (p d old k u : Nat) (hp : p≤18) (hd : d≤1)
    (ho : old=2 ∨ old=11) (hk : k=(p+d)/10)
    (he : u=(p+old/10)%10+(old+k)%10) (hu : u=8 ∨ u=9) :
    p=6 ∨ p=7 ∨ p=15 ∨ p=16 := by
  have ob : old<12 := by omega
  subst k u
  exact finite_p41 ⟨p,Nat.lt_succ_of_le hp⟩ ⟨d,Nat.lt_succ_of_le hd⟩ ⟨old,ob⟩ ho hu

theorem same_u26_one_return40_frame41
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) :
    U 28=12 → U 29=9 → U 31=9 → P 31=16 → U 32=6 → Q U L 32=9 → U 33=9 → U 35=9 →
    Q U L 35=0 → Q U L 36=1 → Q U L 37=8 → Q U L 40=1 →
    (41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
    carry P (W-39)=0 ∧ carry P 40=0 ∧
    carry U 40=0 ∧ carry (T U L) 40=1 ∧ carry (R U L) 40=0 ∧
    carry (Q U L) 39=0 ∧ nextColumns (Q U L) L 39=9 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 39=9 ∧
    carry (nextColumns (Q U L) L) 39=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 39=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-40)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-40)=1 ∧
    ((P 39=4 ∧ A 39=2+9*carry A (V-39) ∧ carry A 40=carry A (V-39) ∧
      U 39=5 ∧ T U L 39=11 ∧ R U L 39=4 ∧ Q U L 39=8 ∧
      carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 ∧ carry (R U L) (L-40)=0) ∨
     (P 39=5 ∧ A 39=3+9*carry A (V-39) ∧ carry A 40=carry A (V-39) ∧
      U 39=6 ∧ T U L 39=13 ∧ R U L 39=8 ∧ Q U L 39=17 ∧
      carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 ∧ carry (R U L) (L-40)=1))) ∧
    42≤V ∧ 44≤L ∧ P 39=5 ∧ Q U L 39=17 ∧
    U 40=7 ∧ T U L 40=14 ∧ R U L 40=10 ∧
    carry U (L-41)=0 ∧ carry (T U L) (L-41)=1 ∧ carry (R U L) (L-41)=1 ∧
    carry U 41=0 ∧ carry (T U L) 41=1 ∧ carry (R U L) 41=1 ∧
    carry (Q U L) 40=1 ∧
    nextColumns (Q U L) L 40=9 ∧ nextColumns (nextColumns (Q U L) L) (L+1) 40=9 ∧
    carry (nextColumns (Q U L) L) 40=0 ∧ carry (nextColumns (nextColumns (Q U L) L) (L+1)) 40=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-41)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-41)=1 ∧
    carry (Q U L) 41=0 ∧
    nextColumns (Q U L) L 41=9 ∧ nextColumns (nextColumns (Q U L) L) (L+1) 41=9 ∧
    carry (nextColumns (Q U L) L) 41=0 ∧ carry (nextColumns (nextColumns (Q U L) L) (L+1)) 41=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-42)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-42)=1 ∧
    ((P 40=2 ∧ A 40=9 ∧ carry A (V-39)=1 ∧ carry A (V-40)=0 ∧
      carry A (V-41)=0 ∧ carry A 41=1) ∨
     (P 40=11 ∧ A 40=8+9*carry A (V-40) ∧ carry A 41=carry A (V-40))) ∧
    (P 41=6 ∨ P 41=7 ∨ P 41=15 ∨ P 41=16) ∧
    ((U 41=8 ∧ T U L 41=16 ∧ R U L 41=13 ∧ Q U L 41=8 ∧
      carry U (L-42)=0 ∧ carry (T U L) (L-42)=0 ∧ carry (R U L) (L-42)=1) ∨
     (U 41=9 ∧ T U L 41=18 ∧ R U L 41=18 ∧ Q U L 41=17 ∧
      carry U (L-42)=0 ∧ carry (T U L) (L-42)=1 ∧ carry (R U L) (L-42)=0)) := by
  intro u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one q37eight q40one
  have previous := same_u26_one_zero_return_eight37_two_rows39 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one q37eight
  refine ⟨previous,?_⟩
  obtain ⟨v41,l43,_p38,_u38,_t38,_r38,_q38,_ph39,pl40,ul40,tl40,rl40,
    ql39,b39,c39,bl39,cl39,bh40,ch40,ports39⟩ := previous
  have h40V : 40<V := by omega
  have h40W : 40<W := by omega
  have h40L : 40<L := by omega
  have h41W : 41<W := by omega
  have h41L : 41<L := by omega
  have cuts40 : carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 := by
    rcases ports39 with ⟨_,_,_,_,_,_,_,u,t,_⟩ | ⟨_,_,_,_,_,_,_,u,t,_⟩ <;> exact ⟨u,t⟩
  have eu : (U 40+carry U (L-41))/10=0 := by
    simpa only [cuts40.1] using (row_high U L 40 hU h40L).symm
  have et : (T U L 40+carry (T U L) (L-41))/10=1 := by
    simpa only [cuts40.2] using (row_high (T U L) L 40 hT h40L).symm
  have er : (R U L 40+carry (R U L) (L-41))/10=carry (R U L) (L-40) :=
    (row_high (R U L) L 40 hR h40L).symm
  have emitT : T U L 40=U 40%10+(U 40+carry U (L-41))%10 := by
    simpa only [T,ul40,Nat.add_zero] using row_ng U L 40 hU h40L hcU
  have emitR : R U L 40=(T U L 40+1)%10+(T U L 40+carry (T U L) (L-41))%10 := by
    simpa only [R,tl40] using row_ng (T U L) L 40 hT h40L hcT
  have emitQ : R U L 40%10+(R U L 40+carry (R U L) (L-41))%10=1 := by
    have e := row_ng (R U L) L 40 hR h40L hcR
    simpa only [Q,rl40,Nat.add_zero,q40one] using e.symm
  have rows40 := one_rows (carry (R U L) (L-40)) (U 40) (T U L 40) (R U L 40)
    (carry U (L-41)) (carry (T U L) (L-41)) (carry (R U L) (L-41))
    (row_bit (R U L) L (L-40) hR (Nat.sub_le _ _))
    (row_bit U L (L-41) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L-41) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L-41) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ
  have ep40 : U 40=P 40%10+(P 39+carry P (W-40))%10 := by
    have e := row_grow P W 39 hP h40W hGrowP
    rw [hPU 40 (by omega),pl40,Nat.add_zero] at e
    exact e
  have pd41 := row_bit P W (W-41) hP (Nat.sub_le _ _)
  have pk40 := row_high P W 40 hP h40W
  have current : P 39=5 ∧ A 39=3+9*carry A (V-39) ∧ carry A 40=carry A (V-39) ∧
      Q U L 39=17 ∧ U 40=7 ∧ T U L 40=14 ∧ R U L 40=10 ∧
      carry U (L-41)=0 ∧ carry (T U L) (L-41)=1 ∧ carry (R U L) (L-41)=1 := by
    rcases ports39 with ⟨p4,a2,al,_u5,_t11,_r4,_q8,_uh,_th,rh0⟩ | ⟨p5,a3,al,_u6,_t13,_r8,q17,_uh,_th,rh1⟩
    · rcases rows40 with ⟨_g,u4,_t,_r,_a,_b,_c⟩ | ⟨g,_,_,_,_,_,_⟩
      · have p40zero := p_zero_four _ _ _ (hP.2.2.1 40 h40W) pd41 pk40
          (by simpa only [u4,p4] using ep40)
        have tr := same_matched_ancestor_transfer A P V 39 2 hA h40V hGrowA hAP (by decide) ⟨a2,al⟩
        exact (no_zero_two _ _ _ _ _ _ (hA.2.2.1 40 h40V)
          (row_bit A V (V-39) hA (Nat.sub_le _ _))
          (by simpa only [al] using row_low A 40) tr p40zero).elim
      · omega
    · rcases rows40 with ⟨g,_,_,_,_,_,_⟩ | ⟨_g,u7,t14,r10,a0,b1,c1⟩
      · omega
      · exact ⟨p5,a3,al,q17,u7,t14,r10,a0,b1,c1⟩
  obtain ⟨p39,a39,al40,q39,u40,t40,r40,uh41,th41,rh41⟩ := current
  have p40cases := p_two_eleven _ _ _ (hP.2.2.1 40 h40W) pd41 pk40
    (by simpa only [u40,p39] using ep40)
  have transfer := same_matched_ancestor_transfer A P V 39 3 hA h40V hGrowA hAP (by decide) ⟨a39,al40⟩
  have ancestor40 := three_ports _ _ _ _ _ _ (hA.2.2.1 40 h40V)
    (row_bit A V (V-39) hA (Nat.sub_le _ _))
    (by simpa only [al40] using row_low A 40) transfer p40cases
  have ul41 : carry U 41=0 := by rw [row_low U 40,u40,ul40]
  have tl41 : carry (T U L) 41=1 := by rw [row_low (T U L) 40,t40,tl40]
  have rl41 : carry (R U L) 41=1 := by rw [row_low (R U L) 40,r40,rl40]
  obtain ⟨qlCases,b40,c40,bl40,cl40,bh41,ch41⟩ := future_double_nine_return_one
    (Q U L) L 39 hQ hB hcQ hcB hcC (by omega) (Or.inr q39) ql39 q40one
      b39 c39 bl39 cl39 bh40 ch40
  have ql40 : carry (Q U L) 40=1 := by
    rcases qlCases with ⟨q8,_⟩ | ⟨_,l1⟩
    · omega
    · exact l1
  obtain ⟨q41cases,ql41,b41,c41,bl41,cl41,bh42,ch42⟩ := future_one_double_nine_step_unrestricted_low
    (Q U L) L 40 hQ hB hcQ hcB hcC hsmall (by omega) q40one
      b40 c40 bl40 cl40 bh41 ch41
  have eu41 : (U 41+carry U (L-42))/10=0 := by
    simpa only [uh41] using (row_high U L 41 hU h41L).symm
  have et41 : (T U L 41+carry (T U L) (L-42))/10=1 := by
    simpa only [th41] using (row_high (T U L) L 41 hT h41L).symm
  have er41 : (R U L 41+carry (R U L) (L-42))/10=1 := by
    simpa only [rh41] using (row_high (R U L) L 41 hR h41L).symm
  have emitT41 : T U L 41=U 41%10+(U 41+carry U (L-42))%10 := by
    simpa only [T,ul41,Nat.add_zero] using row_ng U L 41 hU h41L hcU
  have emitR41 : R U L 41=(T U L 41+1)%10+(T U L 41+carry (T U L) (L-42))%10 := by
    simpa only [R,tl41] using row_ng (T U L) L 41 hT h41L hcT
  have emitQ41 : Q U L 41=(R U L 41+1)%10+(R U L 41+carry (R U L) (L-42))%10 := by
    simpa only [Q,rl41] using row_ng (R U L) L 41 hR h41L hcR
  have rows41 := two41 (U 41) (T U L 41) (R U L 41) (Q U L 41)
    (carry U (L-42)) (carry (T U L) (L-42)) (carry (R U L) (L-42))
    (row_bit U L (L-42) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L-42) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L-42) hR (Nat.sub_le _ _)) eu41 et41 er41 emitT41 emitR41 emitQ41 q41cases
  have u41cases : U 41=8 ∨ U 41=9 := by rcases rows41 with a | b; exact Or.inl a.1; exact Or.inr b.1
  have pl41 : carry P 41=P 40/10 := by simpa only [pl40,Nat.add_zero] using row_low P 40
  have ep41 : U 41=(P 41+P 40/10)%10+(P 40+carry P (W-41))%10 := by
    have e := row_grow P W 40 hP h41W hGrowP
    rw [hPU 41 (by omega),pl41] at e
    exact e
  have p41cases := p41_support _ _ _ _ _ (hP.2.2.1 41 h41W)
    (row_bit P W (W-42) hP (Nat.sub_le _ _)) p40cases
    (row_high P W 41 hP h41W) ep41 u41cases
  have p0 : P 0=10 := by
    have lowA1 : carry A 1=0 := by change (A 0+0)/10=0; rw [hA0]
    have e := next_column_overflow_outer A V hA.1 hGrowA
    rw [hAP 0 (by omega),hA0,lowA1] at e
    omega
  have not41 : V≠41 := by
    intro veq
    have e := hP.2.2.2.1 41 h41W
    have ind : W-1-41=0 := by omega
    rw [ind,p0] at e
    omega
  refine ⟨by omega,by omega,p39,q39,u40,t40,r40,uh41,th41,rh41,ul41,tl41,rl41,
    ql40,b40,c40,bl40,cl40,bh41,ch41,ql41,b41,c41,bl41,cl41,bh42,ch42,ancestor40,p41cases,?_⟩
  exact rows41

#print axioms same_u26_one_return40_frame41
end P196.Research.SeventeenOneU26OneReturn40Frame41
