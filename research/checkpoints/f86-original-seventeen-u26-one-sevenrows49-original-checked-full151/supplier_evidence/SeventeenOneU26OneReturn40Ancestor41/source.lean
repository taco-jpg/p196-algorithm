import SeventeenOneU26OneReturn40Frame41
namespace P196.Research.SeventeenOneU26OneReturn40Ancestor41
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.SeventeenOneU26OneReturn40Frame41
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


private theorem left_one_ports (a p : Nat) (ha : a<10)
    (hp : p=6 ∨ p=7 ∨ p=15 ∨ p=16) (he : p=(a+1)%10+9) :
    (p=15 ∧ a=5) ∨ (p=16 ∧ a=6) := by
  omega

private theorem eight_ports (a low alpha beta delta p : Nat)
    (ha : a≤18) (hb : alpha≤1) (hl : low=(a+alpha)/10)
    (h : CarryTransfer 8 a low alpha beta delta p)
    (hp : p=6 ∨ p=7 ∨ p=15 ∨ p=16) :
    (p=7 ∧ a=9 ∧ alpha=1 ∧ beta=0 ∧ delta=0 ∧ low=1) ∨
    (p=15 ∧ a=7+9*beta ∧ low=beta) ∨
    (p=16 ∧ a=8+9*beta ∧ low=beta) := by
  rcases h with ⟨he,heLow⟩ | ⟨a9,a1,b0,d0,l1,pl⟩ | h
  · rcases hp with p6 | p7 | p15 | p16
    · omega
    · omega
    · exact Or.inr (Or.inl ⟨p15,by omega,heLow⟩)
    · exact Or.inr (Or.inr ⟨p16,by omega,heLow⟩)
  · exact Or.inl ⟨by omega,a9,a1,b0,d0,l1⟩
  · have e := h.2.2.2.2.2
    omega

private theorem p_carries (old p d k low : Nat) (ho : old=2 ∨ old=11)
    (hp : p=7 ∨ p=15 ∨ p=16) (hd : d≤1)
    (hk : k=(p+d)/10) (hl : low=(p+old/10)/10) :
    (p=7 ∧ low=0 ∧ k=0) ∨ ((p=15 ∨ p=16) ∧ low=1 ∧ k=1) := by
  rcases ho with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;> omega

private theorem emit_fifteen (old d k u : Nat) (ho : old=2 ∨ old=11)
    (hd : d≤1) (hk : k=(15+d)/10)
    (he : u=(15+old/10)%10+(old+k)%10) : u=8 := by
  rcases ho with rfl | rfl <;> omega

private theorem emit_seven_sixteen (old p d k u : Nat) (ho : old=2 ∨ old=11)
    (hp : p=7 ∨ p=16) (hd : d≤1) (hk : k=(p+d)/10)
    (he : u=(p+old/10)%10+(old+k)%10) : u=9 := by
  rcases ho with rfl | rfl <;> rcases hp with rfl | rfl <;> omega

theorem same_u26_one_return40_ancestor41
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
    ((41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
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
     (P 40=11 ∧ P 41=16 ∧ A 41=8+9*carry A (V-41) ∧ carry A 42=carry A (V-41) ∧ 43≤V ∧ 45≤L)) := by
  intro u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one q37eight q40one
  have previous := same_u26_one_return40_frame41 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one q37eight q40one
  refine ⟨previous,?_⟩
  obtain ⟨older,v42,l44,_p39,_q39,_u40,_t40,_r40,_uh41,_th41,_rh41,_ul41,_tl41,_rl41,
    _ql40,_b40,_c40,_bl40,_cl40,_bh41,_ch41,_ql41,_b41,_c41,_bl41,_cl41,_bh42,_ch42,
    ancestor40,p41old,rows41⟩ := previous
  obtain ⟨_v41,_l43,_p38,_u38,_t38,_r38,_q38,_ph39,pl40,_⟩ := older
  have h41V : 41<V := by omega
  have h41W : 41<W := by omega
  have p40cases : P 40=2 ∨ P 40=11 := by
    rcases ancestor40 with a | b
    · exact Or.inl a.1
    · exact Or.inr b.1
  have ports : ((P 40=2 ∧ P 41=15 ∧ A 41=5 ∧ carry A (V-41)=0 ∧ carry A 42=0 ∧ 43≤V ∧ 45≤L) ∨
     (P 40=2 ∧ P 41=16 ∧ A 41=6 ∧ carry A (V-41)=0 ∧ carry A 42=0 ∧ 43≤V ∧ 45≤L) ∨
     (P 40=11 ∧ P 41=7 ∧ A 41=9 ∧ carry A (V-40)=1 ∧ carry A (V-41)=0 ∧
       carry A (V-42)=0 ∧ carry A 42=1) ∨
     (P 40=11 ∧ P 41=15 ∧ A 41=7+9*carry A (V-41) ∧ carry A 42=carry A (V-41) ∧ 43≤V ∧ 45≤L) ∨
     (P 40=11 ∧ P 41=16 ∧ A 41=8+9*carry A (V-41) ∧ carry A 42=carry A (V-41) ∧ 43≤V ∧ 45≤L)) := by
    rcases ancestor40 with ⟨p2,a9,_aBack39,_aBack40,aBack41,al41⟩ | ⟨p11,a8,al41⟩
    · have aHigh := row_high A V 41 hA h41V
      rw [aBack41] at aHigh
      have aSmall : A 41<10 := by omega
      have epA : P 41=(A 41+1)%10+9 := by
        have e := row_grow A V 40 hA h41V hGrowA
        rw [hAP 41 (by omega),a9,al41,aBack41] at e
        simpa only [Nat.add_zero,Nat.reduceMod] using e
      rcases left_one_ports (A 41) (P 41) aSmall p41old epA with ⟨p15,a5⟩ | ⟨p16,a6⟩
      · have al42 : carry A 42=0 := by rw [row_low A 41,a5,al41]
        have matched : carry A 42=carry A (V-41) := by rw [al42,aBack41]
        have room := matched_successor_interior A V 41 h41V hA0 hGrowA matched
        exact Or.inl ⟨p2,p15,a5,aBack41,al42,by omega,by omega⟩
      · have al42 : carry A 42=0 := by rw [row_low A 41,a6,al41]
        have matched : carry A 42=carry A (V-41) := by rw [al42,aBack41]
        have room := matched_successor_interior A V 41 h41V hA0 hGrowA matched
        exact Or.inr (Or.inl ⟨p2,p16,a6,aBack41,al42,by omega,by omega⟩)
    · have tr := same_matched_ancestor_transfer A P V 40 8 hA h41V hGrowA hAP (by decide) ⟨a8,al41⟩
      have aBound := hA.2.2.1 41 h41V
      have aBit := row_bit A V (V-40) hA (Nat.sub_le _ _)
      have aLow : carry A 42=(A 41+carry A (V-40))/10 := by
        simpa only [al41] using row_low A 41
      rcases eight_ports _ _ _ _ _ _ aBound aBit aLow tr p41old with
        ⟨p7,a9,alpha1,beta0,delta0,low1⟩ | ⟨p15,a7,matched⟩ | ⟨p16,a8,matched⟩
      · exact Or.inr (Or.inr (Or.inl ⟨p11,p7,a9,alpha1,beta0,delta0,low1⟩))
      · have room := matched_successor_interior A V 41 h41V hA0 hGrowA matched
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p11,p15,a7,matched,by omega,by omega⟩)))
      · have room := matched_successor_interior A V 41 h41V hA0 hGrowA matched
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p11,p16,a8,matched,by omega,by omega⟩)))
  have p41cases : P 41=7 ∨ P 41=15 ∨ P 41=16 := by
    rcases ports with a | b | c | d | e
    · exact Or.inr (Or.inl a.2.1)
    · exact Or.inr (Or.inr b.2.1)
    · exact Or.inl c.2.1
    · exact Or.inr (Or.inl d.2.1)
    · exact Or.inr (Or.inr e.2.1)
  have pl41 : carry P 41=P 40/10 := by simpa only [pl40,Nat.add_zero] using row_low P 40
  have pl42 : carry P 42=(P 41+P 40/10)/10 := by simpa only [pl41] using row_low P 41
  have ph41 := row_high P W 41 hP h41W
  have pAfter := row_bit P W (W-42) hP (Nat.sub_le _ _)
  have pcarries := p_carries _ _ _ _ _ p40cases p41cases pAfter ph41 pl42
  have ep41 : U 41=(P 41+P 40/10)%10+(P 40+carry P (W-41))%10 := by
    have e := row_grow P W 40 hP h41W hGrowP
    rw [hPU 41 (by omega),pl41] at e
    exact e
  have tags8 : P 41=15 → U 41=8 ∧ Q U L 41=8 := by
    intro p15
    have u8 := emit_fifteen (P 40) (carry P (W-42)) (carry P (W-41)) (U 41)
      p40cases pAfter (by simpa only [p15] using ph41) (by simpa only [p15] using ep41)
    have q8 : Q U L 41=8 := by
      rcases rows41 with a | b
      · exact a.2.2.2.1
      · have u9 := b.1
        omega
    exact ⟨u8,q8⟩
  have tags9 : P 41=7 ∨ P 41=16 → U 41=9 ∧ Q U L 41=17 := by
    intro hp
    have u9 := emit_seven_sixteen (P 40) (P 41) (carry P (W-42)) (carry P (W-41)) (U 41)
      p40cases hp pAfter ph41 ep41
    have q17 : Q U L 41=17 := by
      rcases rows41 with a | b
      · have u8 := a.1
        omega
      · exact b.2.2.2.1
    exact ⟨u9,q17⟩
  exact ⟨p41cases,pcarries,tags8,tags9,ports⟩

#print axioms same_u26_one_return40_ancestor41
end P196.Research.SeventeenOneU26OneReturn40Ancestor41
