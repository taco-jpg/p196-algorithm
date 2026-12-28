import SeventeenOneU26OneReturn40Ancestor41
import DoubleNineSeventeenFutureSupport
namespace P196.Research.SeventeenOneU26OneReturn40FourRows42
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.SeventeenOneU26OneReturn40Ancestor41 P196.Research.DoubleNineSeventeenFutureSupport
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


private theorem fifteen_impossible (u t a b p k : Nat) (hk : k≤1)
    (eu : (u+a)/10=0) (et : (t+b)/10=0)
    (ht : t=u%10+(u+a)%10) (he : u=(p+1)%10+(15+k)%10) : False := by
  have us : u<10 := by omega
  have uas : u+a<10 := by omega
  rw [Nat.mod_eq_of_lt us,Nat.mod_eq_of_lt uas] at ht
  omega

private theorem incoming_lower_six (old p low k u : Nat) (hk : k≤1)
    (ho : old=7 ∨ old=16) (he : u=(p+low)%10+(old+k)%10) : 6≤u := by
  rcases ho with rfl | rfl <;> omega

private theorem seven_impossible (p low k : Nat) (hk : k≤1)
    (he : 6=(p+low)%10+(7+k)%10) : False := by omega

private def FourRows (u t r q a b c : Nat) : Prop :=
  u=6 ∧ t=13 ∧ a=1 ∧
  ((r=7 ∧ q=15 ∧ b=0 ∧ c=0) ∨ (r=7 ∧ q=16 ∧ b=0 ∧ c=1) ∨
   (r=8 ∧ q=17 ∧ b=1 ∧ c=0) ∨ (r=8 ∧ q=18 ∧ b=1 ∧ c=1))

private theorem finite_four : ∀ (u : Fin 10) (a b c : Fin 2),
    let t := u.val%10+(u.val+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    let q := (r+1)%10+(r+c.val)%10
    (u.val+a.val)/10=0 → (t+b.val)/10=1 → (r+c.val)/10=0 → 6≤u.val →
    (q=1 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=10 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18) →
    FourRows u.val t r q a.val b.val c.val := by
  unfold FourRows
  dsimp only
  decide

private theorem four_rows (u t r q a b c : Nat) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (eu : (u+a)/10=0) (et : (t+b)/10=1) (er : (r+c)/10=0)
    (ht : t=u%10+(u+a)%10) (hr : r=(t+1)%10+(t+b)%10)
    (hq : q=(r+1)%10+(r+c)%10) (hu : 6≤u)
    (hqs : q=1 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=10 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18) :
    FourRows u t r q a b c := by
  have ub : u<10 := by omega
  subst t r q
  exact finite_four ⟨u,ub⟩ ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ eu et er hu hqs

private theorem incoming_nine (p d k : Nat) (hp : p≤18) (hd : d≤1)
    (hk : k=(p+d)/10) (he : 6=(p+1)%10+(16+k)%10) : p=9 ∧ k=0 ∧ d=0 := by
  have kb : k≤1 := by omega
  have cases : k=0 ∨ k=1 := by omega
  rcases cases with rfl | rfl <;> omega

private theorem transfer_to_nine (base a low alpha beta delta : Nat) (hb : base≤9)
    (h : CarryTransfer base a low alpha beta delta 9) : a+base=9+9*beta ∧ low=beta := by
  rcases h with normal | lower | upper
  · exact normal
  · have e := lower.2.2.2.2.2
    omega
  · have e := upper.2.2.2.2.2
    omega

private theorem high_fifteen (q d k : Nat) (hq : 15≤q ∧ q≤18) (hd : d≤1)
    (hk : k=(q+d)/10) : k=1 := by omega

private theorem emitted_minus_one (q x : Nat) (hq : 15≤q ∧ q≤18)
    (he : x=(q+1)%10+(17+1)%10) : x+1=q := by omega

theorem same_u26_one_return40_four_rows42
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
    (((41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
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
      carry U (L-42)=0 ∧ carry (T U L) (L-42)=1 ∧ carry (R U L) (L-42)=0))) ∧
    (P 41=7 ∨ P 41=15 ∨ P 41=16) ∧
    ((P 41=7 ∧ carry P 42=0 ∧ carry P (W-41)=0) ∨
     ((P 41=15 ∨ P 41=16) ∧ carry P 42=1 ∧ carry P (W-41)=1)) ∧
    (P 41=15 → U 41=8 ∧ Q U L 41=8) ∧
    (P 41=7 ∨ P 41=16 → U 41=9 ∧ Q U L 41=17) ∧
    ((P 40=2 ∧ P 41=15 ∧ A 41=5 ∧ carry A (V-41)=0 ∧ carry A 42=0 ∧ 43≤V ∧ 45≤L) ∨
     (P 40=2 ∧ P 41=16 ∧ A 41=6 ∧ carry A (V-41)=0 ∧ carry A 42=0 ∧ 43≤V ∧ 45≤L) ∨
     (P 40=11 ∧ P 41=7 ∧ A 41=9 ∧ carry A (V-40)=1 ∧ carry A (V-41)=0 ∧
       carry A (V-42)=0 ∧ carry A 42=1) ∨
     (P 40=11 ∧ P 41=15 ∧ A 41=7+9*carry A (V-41) ∧ carry A 42=carry A (V-41) ∧ 43≤V ∧ 45≤L) ∨
     (P 40=11 ∧ P 41=16 ∧ A 41=8+9*carry A (V-41) ∧ carry A 42=carry A (V-41) ∧ 43≤V ∧ 45≤L))) ∧
    44≤V ∧ 46≤L ∧ P 41=16 ∧ U 41=9 ∧ Q U L 41=17 ∧
    P 42=9 ∧ carry P 43=1 ∧ carry P (W-42)=0 ∧ carry P (W-43)=0 ∧
    U 42=6 ∧ T U L 42=13 ∧ carry U (L-43)=1 ∧
    carry U 43=0 ∧ carry (T U L) 43=1 ∧ carry (R U L) 43=0 ∧
    carry (Q U L) 42=1 ∧ carry (Q U L) 43=1 ∧
    carry (nextColumns (Q U L) L) 42=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 42=0 ∧
    nextColumns (Q U L) L 42+1=Q U L 42 ∧
    ((R U L 42=7 ∧ Q U L 42=15 ∧ carry (T U L) (L-43)=0 ∧ carry (R U L) (L-43)=0) ∨
     (R U L 42=7 ∧ Q U L 42=16 ∧ carry (T U L) (L-43)=0 ∧ carry (R U L) (L-43)=1) ∨
     (R U L 42=8 ∧ Q U L 42=17 ∧ carry (T U L) (L-43)=1 ∧ carry (R U L) (L-43)=0) ∨
     (R U L 42=8 ∧ Q U L 42=18 ∧ carry (T U L) (L-43)=1 ∧ carry (R U L) (L-43)=1)) ∧
    ((P 40=2 ∧ A 42=3+9*carry A (V-42) ∧ carry A 43=carry A (V-42)) ∨
     (P 40=11 ∧ A 42=1+9*carry A (V-42) ∧ carry A 43=carry A (V-42))) := by
  intro u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one q37eight q40one
  have previous := same_u26_one_return40_ancestor41 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one q37eight q40one
  refine ⟨previous,?_⟩
  obtain ⟨frame,p41cases,pcarries,tags8,tags9,ports41⟩ := previous
  obtain ⟨_older,v42,l44,_p39,_q39,_u40,_t40,_r40,_uh41,_th41,_rh41,ul41,tl41,rl41,
    _ql40,_b40,_c40,_bl40,_cl40,_bh41,_ch41,ql41,b41,c41,bl41,cl41,bh42,ch42,
    _ancestor40,_p41old,rows41⟩ := frame
  have h42W : 42<W := by omega
  have h42L : 42<L := by omega
  have uh42 : carry U (L-42)=0 := by
    rcases rows41 with a | b
    · exact a.2.2.2.2.1
    · exact b.2.2.2.2.1
  have ul42 : carry U 42=0 := by
    rcases rows41 with a | b
    · rw [row_low U 41,a.1,ul41]
    · rw [row_low U 41,b.1,ul41]
  have tl42 : carry (T U L) 42=1 := by
    rcases rows41 with a | b
    · rw [row_low (T U L) 41,a.2.1,tl41]
    · rw [row_low (T U L) 41,b.2.1,tl41]
  have rl42 : carry (R U L) 42=1 := by
    rcases rows41 with a | b
    · rw [row_low (R U L) 41,a.2.2.1,rl41]
    · rw [row_low (R U L) 41,b.2.2.1,rl41]
  have eu : (U 42+carry U (L-43))/10=0 := by
    simpa only [uh42] using (row_high U L 42 hU h42L).symm
  have emitT : T U L 42=U 42%10+(U 42+carry U (L-43))%10 := by
    simpa only [T,ul42,Nat.add_zero] using row_ng U L 42 hU h42L hcU
  have emitR : R U L 42=(T U L 42+1)%10+(T U L 42+carry (T U L) (L-43))%10 := by
    simpa only [R,tl42] using row_ng (T U L) L 42 hT h42L hcT
  have emitQ : Q U L 42=(R U L 42+1)%10+(R U L 42+carry (R U L) (L-43))%10 := by
    simpa only [Q,rl42] using row_ng (R U L) L 42 hR h42L hcR
  have ep42 : U 42=(P 42+carry P 42)%10+(P 41+carry P (W-42))%10 := by
    have e := row_grow P W 41 hP h42W hGrowP
    rw [hPU 42 (by omega)] at e
    exact e
  have pBit := row_bit P W (W-42) hP (Nat.sub_le _ _)
  have not15 : P 41≠15 := by
    intro p15
    have u8 := (tags8 p15).1
    have th42 : carry (T U L) (L-42)=0 := by
      rcases rows41 with a | b
      · exact a.2.2.2.2.2.1
      · have u9 := b.1
        omega
    have pl42 : carry P 42=1 := by
      rcases pcarries with ⟨p7,_,_⟩ | ⟨_,l1,_⟩
      · omega
      · exact l1
    have et : (T U L 42+carry (T U L) (L-43))/10=0 := by
      simpa only [th42] using (row_high (T U L) L 42 hT h42L).symm
    exact fifteen_impossible (U 42) (T U L 42) (carry U (L-43))
      (carry (T U L) (L-43)) (P 42) (carry P (W-42)) pBit eu et emitT
      (by simpa only [p15,pl42] using ep42)
  have pSevenSixteen : P 41=7 ∨ P 41=16 := by
    rcases p41cases with p7 | p15 | p16
    · exact Or.inl p7
    · exact (not15 p15).elim
    · exact Or.inr p16
  obtain ⟨u41,q41⟩ := tags9 pSevenSixteen
  have cuts42 : carry (T U L) (L-42)=1 ∧ carry (R U L) (L-42)=0 := by
    rcases rows41 with a | b
    · have u8 := a.1
      omega
    · exact ⟨b.2.2.2.2.2.1,b.2.2.2.2.2.2⟩
  have et : (T U L 42+carry (T U L) (L-43))/10=1 := by
    simpa only [cuts42.1] using (row_high (T U L) L 42 hT h42L).symm
  have er : (R U L 42+carry (R U L) (L-43))/10=0 := by
    simpa only [cuts42.2] using (row_high (R U L) L 42 hR h42L).symm
  have lower := incoming_lower_six (P 41) (P 42) (carry P 42) (carry P (W-42)) (U 42)
    pBit pSevenSixteen ep42
  obtain ⟨ql42,bl42,cl42,qSupport,_bSupport⟩ := future_double_nine_seventeen_next_support
    (Q U L) L 41 hQ hB hcQ hcB hcC hsmall h42L q41 ql41 b41 c41 bl41 cl41 bh42 ch42
  have four := four_rows (U 42) (T U L 42) (R U L 42) (Q U L 42)
    (carry U (L-43)) (carry (T U L) (L-43)) (carry (R U L) (L-43))
    (row_bit U L (L-43) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L-43) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L-43) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ lower qSupport
  obtain ⟨u42,t42,uh43,four⟩ := four
  have p41 : P 41=16 := by
    rcases pSevenSixteen with p7 | p16
    · exact (seven_impossible (P 42) (carry P 42) (carry P (W-42)) pBit
        (by simpa only [u42,p7] using ep42)).elim
    · exact p16
  have pl42 : carry P 42=1 := by
    rcases pcarries with ⟨p7,_,_⟩ | ⟨_,l1,_⟩
    · omega
    · exact l1
  obtain ⟨p42,ph42,ph43⟩ := incoming_nine (P 42) (carry P (W-43)) (carry P (W-42))
    (hP.2.2.1 42 h42W) (row_bit P W (W-43) hP (Nat.sub_le _ _))
    (row_high P W 42 hP h42W) (by simpa only [u42,p41,pl42] using ep42)
  have pl43 : carry P 43=1 := by rw [row_low P 42,p42,pl42]
  have ancestors : 44≤V ∧
      ((P 40=2 ∧ A 42=3+9*carry A (V-42) ∧ carry A 43=carry A (V-42)) ∨
       (P 40=11 ∧ A 42=1+9*carry A (V-42) ∧ carry A 43=carry A (V-42))) := by
    rcases ports41 with a | b | c | d | e
    · have p15 := a.2.1
      omega
    · obtain ⟨p2,_p16,a6,ah41,al42,v43,_l45⟩ := b
      have h42V : 42<V := by omega
      have mat : Matched A V 41 6 := by
        constructor
        · rw [a6,ah41]
        · change carry A 42=carry A (V-41)
          rw [al42,ah41]
      have tr := same_matched_ancestor_transfer A P V 41 6 hA h42V hGrowA hAP (by decide) mat
      rw [p42] at tr
      obtain ⟨balance,matched⟩ := transfer_to_nine 6 _ _ _ _ _ (by decide) tr
      change A 42+6=9+9*carry A (V-42) at balance
      change carry A 43=carry A (V-42) at matched
      have a3 : A 42=3+9*carry A (V-42) := by omega
      have room := matched_successor_interior A V 42 h42V hA0 hGrowA matched
      exact ⟨by omega,Or.inl ⟨p2,a3,matched⟩⟩
    · have p7 := c.2.1
      omega
    · have p15 := d.2.1
      omega
    · obtain ⟨p11,_p16,a8,matched41,v43,_l45⟩ := e
      have h42V : 42<V := by omega
      have tr := same_matched_ancestor_transfer A P V 41 8 hA h42V hGrowA hAP (by decide) ⟨a8,matched41⟩
      rw [p42] at tr
      obtain ⟨balance,matched⟩ := transfer_to_nine 8 _ _ _ _ _ (by decide) tr
      change A 42+8=9+9*carry A (V-42) at balance
      change carry A 43=carry A (V-42) at matched
      have a1 : A 42=1+9*carry A (V-42) := by omega
      have room := matched_successor_interior A V 42 h42V hA0 hGrowA matched
      exact ⟨by omega,Or.inr ⟨p11,a1,matched⟩⟩
  have ul43 : carry U 43=0 := by rw [row_low U 42,u42,ul42]
  have tl43 : carry (T U L) 43=1 := by rw [row_low (T U L) 42,t42,tl42]
  have rl43 : carry (R U L) 43=0 := by
    rcases four with a | b | c | d
    · rw [row_low (R U L) 42,a.1,rl42]
    · rw [row_low (R U L) 42,b.1,rl42]
    · rw [row_low (R U L) 42,c.1,rl42]
    · rw [row_low (R U L) 42,d.1,rl42]
  have qBounds : 15≤Q U L 42 ∧ Q U L 42≤18 := by
    rcases four with a | b | c | d
    · rw [a.2.1]; decide
    · rw [b.2.1]; decide
    · rw [c.2.1]; decide
    · rw [d.2.1]; decide
  have ql43 : carry (Q U L) 43=1 := by
    have e := row_low (Q U L) 42
    rw [ql42] at e
    change carry (Q U L) 43=(Q U L 42+1)/10 at e
    omega
  have qh42 : carry (Q U L) (L-42)=1 :=
    high_fifteen _ _ _ qBounds (row_bit (Q U L) L (L-43) hQ (Nat.sub_le _ _))
      (row_high (Q U L) L 42 hQ h42L)
  have bRelation : nextColumns (Q U L) L 42+1=Q U L 42 := by
    have e := row_grow (Q U L) L 41 hQ h42L hcQ
    rw [q41,ql42,qh42] at e
    exact emitted_minus_one _ _ qBounds e
  exact ⟨ancestors.1,by omega,p41,u41,q41,p42,pl43,ph42,ph43,u42,t42,uh43,ul43,tl43,rl43,
    ql42,ql43,bl42,cl42,bRelation,four,ancestors.2⟩

#print axioms same_u26_one_return40_four_rows42
end P196.Research.SeventeenOneU26OneReturn40FourRows42
