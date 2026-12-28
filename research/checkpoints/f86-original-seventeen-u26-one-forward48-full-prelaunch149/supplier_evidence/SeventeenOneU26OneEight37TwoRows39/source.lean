import SeventeenOneU26OneEight37Frame38
namespace P196.Research.SeventeenOneU26OneEight37TwoRows39
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneEight37Frame38
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.OneEightOneFutureFrames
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

private def TwoRows (u t r q a b c : Nat) : Prop :=
  (u=5 ∧ t=11 ∧ r=4 ∧ q=8 ∧ a=0 ∧ b=1 ∧ c=0) ∨
  (u=6 ∧ t=13 ∧ r=8 ∧ q=17 ∧ a=0 ∧ b=1 ∧ c=1)

private theorem finite_two_rows : ∀ (u : Fin 10) (a b c : Fin 2),
    let t := (u.val+1)%10+(u.val+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    let q := r%10+(r+c.val)%10
    (u.val+a.val)/10=0 → (t+b.val)/10=1 → (r+c.val)/10=0 →
    (q=8 ∨ q=17) → TwoRows u.val t r q a.val b.val c.val := by
  unfold TwoRows
  dsimp only
  decide

private theorem two_rows (u t r q a b c : Nat)
    (hu : u≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (eu : (u+a)/10=0) (et : (t+b)/10=1) (er : (r+c)/10=0)
    (ht : t=(u+1)%10+(u+a)%10)
    (hr : r=(t+1)%10+(t+b)%10) (hq : q=r%10+(r+c)%10)
    (qc : q=8 ∨ q=17) : TwoRows u t r q a b c := by
  have ub : u<10 := by omega
  subst t r q
  exact finite_two_rows ⟨u,ub⟩ ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ eu et er qc

private theorem finite_p : ∀ (p : Fin 19) (d : Fin 2),
    let u := (p.val+1)%10+(p.val+d.val)/10
    (u=5 ∨ u=6) → p.val=4 ∨ p.val=13 ∨ p.val=5 ∨ p.val=14 := by decide

private theorem p_cases (p d k u : Nat) (hp : p≤18) (hd : d≤1)
    (hk : k=(p+d)/10) (he : u=(p+1)%10+k) (hu : u=5 ∨ u=6) :
    p=4 ∨ p=13 ∨ p=5 ∨ p=14 := by
  subst k u
  exact finite_p ⟨p,Nat.lt_succ_of_le hp⟩ ⟨d,Nat.lt_succ_of_le hd⟩ hu

private theorem matched_two_port (a low alpha beta delta p : Nat)
    (ha : a≤18) (hx : alpha≤1) (hl : low=(a+alpha)/10)
    (h : CarryTransfer 2 a low alpha beta delta p)
    (hp : p=4 ∨ p=13 ∨ p=5 ∨ p=14) :
    (p=4 ∧ a=2+9*beta ∧ low=beta) ∨ (p=5 ∧ a=3+9*beta ∧ low=beta) := by
  rcases h with h | h | h
  · obtain ⟨he,heLow⟩ := h
    rcases hp with h4 | h13 | h5 | h14 <;> omega
  · have he := h.2.2.2.2.2
    omega
  · have he := h.2.2.2.2.2
    omega

private theorem bit_ten_mod (b : Nat) (hb : b≤1) : (10+b)%10=b := by omega
private theorem small_p_high (p b : Nat) (hp : p=4 ∨ p=5) (hb : b≤1) : (p+b)/10=0 := by omega
theorem same_u26_one_zero_return_eight37_two_rows39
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
    Q U L 35=0 → Q U L 36=1 → Q U L 37=8 →
    41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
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
      carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 ∧ carry (R U L) (L-40)=1)) := by
  intro u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one q37eight
  obtain ⟨v40,l42,_p37,p38,a38,al39,pl39,u38,t38,r38,q38,ul39,tl39,rl39,
    uh39,th39,rh39,ql38,b38,c38,bl38,cl38,bh39,ch39⟩ :=
    same_u26_one_zero_return_eight37_frame38 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one q37eight
  have h39V : 39<V := by omega
  have h39W : 39<W := by omega
  have h39L : 39<L := by omega
  obtain ⟨qc,ql39,b39,c39,bl39,cl39,bh40,ch40⟩ := future_one_double_nine_step
    (Q U L) L 38 hQ hB hcQ hcB hcC hsmall (by omega) q38 ql38 b38 c38 bl38 cl38 bh39 ch39
  have ub := row_bit U L (L-40) hU (Nat.sub_le _ _)
  have tb := row_bit (T U L) L (L-40) hT (Nat.sub_le _ _)
  have rb := row_bit (R U L) L (L-40) hR (Nat.sub_le _ _)
  have eu : (U 39+carry U (L-40))/10=0 := by
    simpa only [uh39] using (row_high U L 39 hU h39L).symm
  have et : (T U L 39+carry (T U L) (L-40))/10=1 := by
    simpa only [th39] using (row_high (T U L) L 39 hT h39L).symm
  have er : (R U L 39+carry (R U L) (L-40))/10=0 := by
    simpa only [rh39] using (row_high (R U L) L 39 hR h39L).symm
  have emitT : T U L 39=(U 39+1)%10+(U 39+carry U (L-40))%10 := by
    simpa only [T,ul39] using row_ng U L 39 hU h39L hcU
  have emitR : R U L 39=(T U L 39+1)%10+(T U L 39+carry (T U L) (L-40))%10 := by
    simpa only [R,tl39] using row_ng (T U L) L 39 hT h39L hcT
  have emitQ : Q U L 39=R U L 39%10+(R U L 39+carry (R U L) (L-40))%10 := by
    simpa only [Q,rl39,Nat.add_zero] using row_ng (R U L) L 39 hR h39L hcR
  have rows := two_rows (U 39) (T U L 39) (R U L 39) (Q U L 39)
    (carry U (L-40)) (carry (T U L) (L-40)) (carry (R U L) (L-40))
    (hU.2.2.1 39 h39L) ub tb rb eu et er emitT emitR emitQ qc
  have us : U 39=5 ∨ U 39=6 := by rcases rows with a | b; exact Or.inl a.1; exact Or.inr b.1
  have pb := row_bit P W (W-39) hP (Nat.sub_le _ _)
  have db := row_bit P W (W-40) hP (Nat.sub_le _ _)
  have ep : U 39=(P 39+1)%10+carry P (W-39) := by
    have he := row_grow P W 38 hP h39W hGrowP
    rw [hPU 39 (by omega),p38,pl39,bit_ten_mod _ pb] at he
    exact he
  have pc := p_cases _ _ _ _ (hP.2.2.1 39 h39W) db (row_high P W 39 hP h39W) ep us
  have mat38 : Matched A V 38 2 := ⟨a38,al39⟩
  have tr := same_matched_ancestor_transfer A P V 38 2 hA h39V hGrowA hAP (by decide) mat38
  have ports := matched_two_port _ _ _ _ _ _ (hA.2.2.1 39 h39V)
    (row_bit A V (V-38) hA (Nat.sub_le _ _)) (by simpa only [al39] using row_low A 39) tr pc
  have psmall : P 39=4 ∨ P 39=5 := by rcases ports with a | b; exact Or.inl a.1; exact Or.inr b.1
  have al40 : carry A 40=carry A (V-39) := by rcases ports with a | b; exact a.2.2; exact b.2.2
  have h40V : 40<V := matched_successor_interior A V 39 h39V hA0 hGrowA al40
  have ph39 : carry P (W-39)=0 :=
    (row_high P W 39 hP h39W).trans (small_p_high _ _ psmall db)
  have pl40 : carry P 40=0 := by
    have he := row_low P 39
    rw [pl39] at he
    rcases psmall with p4 | p5
    · simpa only [p4] using he
    · simpa only [p5] using he
  have ul40 : carry U 40=0 := by
    have he := row_low U 39
    rw [ul39] at he
    rcases us with u5 | u6
    · simpa only [u5] using he
    · simpa only [u6] using he
  have tl40 : carry (T U L) 40=1 := by
    have he := row_low (T U L) 39
    rw [tl39] at he
    rcases rows with a | b
    · simpa only [a.2.1] using he
    · simpa only [b.2.1] using he
  have rl40 : carry (R U L) 40=0 := by
    have he := row_low (R U L) 39
    rw [rl39] at he
    rcases rows with a | b
    · simpa only [a.2.2.1] using he
    · simpa only [b.2.2.1] using he
  refine ⟨by omega,by omega,p38,u38,t38,r38,q38,ph39,pl40,ul40,tl40,rl40,
    ql39,b39,c39,bl39,cl39,bh40,ch40,?_⟩
  rcases ports with a | b
  · obtain ⟨p4,a2,al⟩ := a
    have u5 : U 39=5 := by simpa only [p4,ph39,Nat.add_zero] using ep
    rcases rows with row | row
    · exact Or.inl ⟨p4,a2,al,row⟩
    · have u6 := row.1
      omega
  · obtain ⟨p5,a3,al⟩ := b
    have u6 : U 39=6 := by simpa only [p5,ph39,Nat.add_zero] using ep
    rcases rows with row | row
    · have u5 := row.1
      omega
    · exact Or.inr ⟨p5,a3,al,row⟩

#print axioms same_u26_one_zero_return_eight37_two_rows39
end P196.Research.SeventeenOneU26OneEight37TwoRows39
