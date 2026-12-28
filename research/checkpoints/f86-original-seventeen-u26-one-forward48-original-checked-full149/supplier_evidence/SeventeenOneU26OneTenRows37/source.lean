import SeventeenOneU26OneOne36High37
import OneSixNineFutureExclusion
namespace P196.Research.SeventeenOneU26OneTenRows37
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneOne36High37
open P196.Research.SeventeenOneU26OneZero35Transitions36
open P196.Research.NineMatchedAncestorPorts
open P196.Research.OneSixNineFutureExclusion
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

private def Rows12 (u t r q a b c : Nat) : Prop :=
      (u=17 ∧ t=14 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=0 ∧ c=1) ∨
      (u=17 ∧ t=14 ∧ r=10 ∧ q=0 ∧ a=0 ∧ b=1 ∧ c=0) ∨
      (u=17 ∧ t=14 ∧ r=10 ∧ q=1 ∧ a=0 ∧ b=1 ∧ c=1) ∨
      (u=17 ∧ t=15 ∧ r=11 ∧ q=3 ∧ a=1 ∧ b=0 ∧ c=1) ∨
      (u=17 ∧ t=15 ∧ r=12 ∧ q=4 ∧ a=1 ∧ b=1 ∧ c=0) ∨
      (u=17 ∧ t=15 ∧ r=12 ∧ q=5 ∧ a=1 ∧ b=1 ∧ c=1) ∨
      (u=18 ∧ t=16 ∧ r=13 ∧ q=6 ∧ a=0 ∧ b=0 ∧ c=0) ∨
      (u=18 ∧ t=16 ∧ r=14 ∧ q=8 ∧ a=0 ∧ b=1 ∧ c=0) ∨
      (u=18 ∧ t=16 ∧ r=14 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
      (u=18 ∧ t=17 ∧ r=15 ∧ q=10 ∧ a=1 ∧ b=0 ∧ c=0) ∨
      (u=18 ∧ t=17 ∧ r=16 ∧ q=12 ∧ a=1 ∧ b=1 ∧ c=0) ∨
      (u=18 ∧ t=17 ∧ r=16 ∧ q=13 ∧ a=1 ∧ b=1 ∧ c=1)
private def Rows10 (u t r q a b c : Nat) : Prop :=
      (u=17 ∧ t=14 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=0 ∧ c=1) ∨
      (u=17 ∧ t=14 ∧ r=10 ∧ q=0 ∧ a=0 ∧ b=1 ∧ c=0) ∨
      (u=17 ∧ t=14 ∧ r=10 ∧ q=1 ∧ a=0 ∧ b=1 ∧ c=1) ∨
      (u=17 ∧ t=15 ∧ r=11 ∧ q=3 ∧ a=1 ∧ b=0 ∧ c=1) ∨
      (u=17 ∧ t=15 ∧ r=12 ∧ q=4 ∧ a=1 ∧ b=1 ∧ c=0) ∨
      (u=17 ∧ t=15 ∧ r=12 ∧ q=5 ∧ a=1 ∧ b=1 ∧ c=1) ∨
      (u=18 ∧ t=16 ∧ r=14 ∧ q=8 ∧ a=0 ∧ b=1 ∧ c=0) ∨
      (u=18 ∧ t=17 ∧ r=15 ∧ q=10 ∧ a=1 ∧ b=0 ∧ c=0) ∨
      (u=18 ∧ t=17 ∧ r=16 ∧ q=12 ∧ a=1 ∧ b=1 ∧ c=0) ∨
      (u=18 ∧ t=17 ∧ r=16 ∧ q=13 ∧ a=1 ∧ b=1 ∧ c=1)

private theorem select_six (u t r q a b c : Nat) (h : Rows12 u t r q a b c) (hq : q=6) :
    u=18 ∧ t=16 ∧ r=13 ∧ a=0 ∧ b=0 ∧ c=0 := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨hu,ht,hr,hq0,ha,hb,hc⟩
  all_goals subst u t r q a b c
  all_goals first | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | omega

private theorem select_eighteen_nine (u t r q a b c : Nat) (h : Rows12 u t r q a b c)
    (hu : u=18) (hq : q=9) : t=16 ∧ r=14 ∧ a=0 ∧ b=1 ∧ c=1 := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨hu0,ht,hr,hq0,ha,hb,hc⟩
  all_goals subst u t r q a b c
  all_goals first | exact ⟨rfl,rfl,rfl,rfl,rfl⟩ | omega

private theorem prune_rows (u t r q a b c : Nat) (h : Rows12 u t r q a b c)
    (h6 : q≠6) (h9 : u=18 → q≠9) : Rows10 u t r q a b c := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨hu,ht,hr,hq,ha,hb,hc⟩
  all_goals subst u t r q a b c
  all_goals first | exact False.elim (h6 rfl) | exact False.elim (h9 rfl rfl) | (unfold Rows10; decide)

private theorem base_eight_lower (a low alpha beta delta p : Nat)
    (ha : a≤18) (hx : alpha≤1) (hl : low=(a+alpha)/10)
    (h : CarryTransfer 8 a low alpha beta delta p) : 7≤p := by
  rcases h with h | h | h
  · obtain ⟨he,hb⟩ := h
    have bc : beta=0 ∨ beta=1 := by omega
    rcases bc with b0 | b1 <;> omega
  · have he := h.2.2.2.2.2
    omega
  · have he := h.2.2.2.2.2
    omega

private theorem finite_port : ∀ (p : Fin 19) (d : Fin 2),
    let k := (p.val+d.val)/10
    let u := p.val%10+8+k
    7≤p.val → u≤9 → p.val=10 ∧ k=1 ∧ u=9 := by decide

private theorem incoming_port (p d k u : Nat) (hp : p≤18) (hd : d≤1)
    (hk : k=(p+d)/10) (he : u=p%10+8+k) (hl : 7≤p) (hu : u≤9) :
    p=10 ∧ k=1 ∧ u=9 := by
  subst k u
  exact finite_port ⟨p,Nat.lt_succ_of_le hp⟩ ⟨d,Nat.lt_succ_of_le hd⟩ hl hu

private theorem bit_eight_small (b : Nat) (hb : b≤1) : 8+b<10 := by omega
private theorem nine_high_zero (b : Nat) (hb : b≤1) (he : 0=(9+b)/10) : b=0 := by omega
private theorem nine_high_one (b : Nat) (hb : b≤1) (he : 1=(9+b)/10) : b=1 := by omega
private theorem zero_high_one_impossible (b : Nat) (hb : b≤1) (he : 1=(0+b)/10) : False := by omega

theorem same_u26_one_zero_return_one36_ten_rows37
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
    Q U L 35=0 → Q U L 36=1 →
    39≤V ∧ 41≤L ∧ P 37+10=U 37 ∧ (P 37=7 ∨ P 37=8) ∧
    A 37=P 37+9*carry A (V-37) ∧ carry A 38=carry A (V-37) ∧ carry P 38=0 ∧
    Q U L 37≠6 ∧ (U 37=18 → Q U L 37≠9) ∧
    ((U 37=17 ∧ T U L 37=14 ∧ R U L 37=9 ∧ Q U L 37=9 ∧ carry U (L-38)=0 ∧ carry (T U L) (L-38)=0 ∧ carry (R U L) (L-38)=1) ∨
      (U 37=17 ∧ T U L 37=14 ∧ R U L 37=10 ∧ Q U L 37=0 ∧ carry U (L-38)=0 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=0) ∨
      (U 37=17 ∧ T U L 37=14 ∧ R U L 37=10 ∧ Q U L 37=1 ∧ carry U (L-38)=0 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=1) ∨
      (U 37=17 ∧ T U L 37=15 ∧ R U L 37=11 ∧ Q U L 37=3 ∧ carry U (L-38)=1 ∧ carry (T U L) (L-38)=0 ∧ carry (R U L) (L-38)=1) ∨
      (U 37=17 ∧ T U L 37=15 ∧ R U L 37=12 ∧ Q U L 37=4 ∧ carry U (L-38)=1 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=0) ∨
      (U 37=17 ∧ T U L 37=15 ∧ R U L 37=12 ∧ Q U L 37=5 ∧ carry U (L-38)=1 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=1) ∨
      (U 37=18 ∧ T U L 37=16 ∧ R U L 37=14 ∧ Q U L 37=8 ∧ carry U (L-38)=0 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=0) ∨
      (U 37=18 ∧ T U L 37=17 ∧ R U L 37=15 ∧ Q U L 37=10 ∧ carry U (L-38)=1 ∧ carry (T U L) (L-38)=0 ∧ carry (R U L) (L-38)=0) ∨
      (U 37=18 ∧ T U L 37=17 ∧ R U L 37=16 ∧ Q U L 37=12 ∧ carry U (L-38)=1 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=0) ∨
      (U 37=18 ∧ T U L 37=17 ∧ R U L 37=16 ∧ Q U L 37=13 ∧ carry U (L-38)=1 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=1)) := by
  intro u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one
  obtain ⟨v39,l41,pport,pcases,a37,al38,pl38,rows⟩ :=
    same_u26_one_zero_return_one36_high37 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one
  have rows12 : Rows12 (U 37) (T U L 37) (R U L 37) (Q U L 37)
      (carry U (L-38)) (carry (T U L) (L-38)) (carry (R U L) (L-38)) := rows
  obtain ⟨_v37,_l39,_p35,_a35,_al36,_t35,_r35,_qc,returns,_exits⟩ :=
    same_u26_one_nine_zero_return_or_exit36 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p31 u32 q32 u33 u35
  obtain ⟨_v38,_l40,_p36,_a36,_al37,_pl37,_ph37,_u36,_t36,_r36,_qeq36,_qb36,
    ul37,tl37,rl37,_uh37,_th37,ql36,b36,bl36,cl36,_future37⟩ := returns q35zero
  have h38V : 38<V := by omega
  have h38W : 38<W := by omega
  have h38L : 38<L := by omega
  have h38P : 38<W+1 := by omega
  have atnext : U 37=18 → carry U (L-38)=0 → P 38=10 ∧ U 38=9 := by
    intro u18 uh0
    have p8 : P 37=8 := by omega
    have mat : Matched A V 37 8 := ⟨by simpa only [p8] using a37,al38⟩
    have tr := same_matched_ancestor_transfer A P V 37 8 hA h38V hGrowA hAP (by decide) mat
    have lowerP : 7≤P 38 := base_eight_lower _ _ _ _ _ _ (hA.2.2.1 38 h38V)
      (row_bit A V (V-37) hA (Nat.sub_le _ _)) (by simpa only [al38] using row_low A 38) tr
    have pb := row_bit P W (W-38) hP (Nat.sub_le _ _)
    have db := row_bit P W (W-39) hP (Nat.sub_le _ _)
    have ep : U 38=P 38%10+8+carry P (W-38) := by
      have he := row_grow P W 37 hP h38W hGrowP
      rw [hPU 38 h38P,p8,pl38,Nat.add_zero] at he
      rw [Nat.mod_eq_of_lt (bit_eight_small _ pb)] at he
      simpa only [Nat.reduceAdd,Nat.add_assoc] using he
    have upperU : U 38≤9 := by
      have he := row_high U L 38 hU h38L
      rw [uh0] at he
      omega
    have result := incoming_port _ _ _ _ (hP.2.2.1 38 h38W) db (row_high P W 38 hP h38W) ep lowerP upperU
    exact ⟨result.1,result.2.2⟩
  have ub := row_bit U L (L-39) hU (Nat.sub_le _ _)
  have tb := row_bit (T U L) L (L-39) hT (Nat.sub_le _ _)
  have rb := row_bit (R U L) L (L-39) hR (Nat.sub_le _ _)
  have no6 : Q U L 37≠6 := by
    intro q6
    obtain ⟨u18,t16,r13,uh0,th0,rh0⟩ := select_six _ _ _ _ _ _ _ rows12 q6
    obtain ⟨_p38,u38⟩ := atnext u18 uh0
    have ul38 : carry U 38=1 := by rw [row_low U 37,u18,ul37]
    have tl38 : carry (T U L) 38=1 := by rw [row_low (T U L) 37,t16,tl37]
    have rl38 : carry (R U L) 38=1 := by rw [row_low (R U L) 37,r13,rl37]
    have uh39 : carry U (L-39)=0 := nine_high_zero _ ub (by simpa only [u38,uh0] using row_high U L 38 hU h38L)
    have t38 : T U L 38=9 := by simpa only [T,u38,ul38,uh39] using row_ng U L 38 hU h38L hcU
    have th39 : carry (T U L) (L-39)=0 := nine_high_zero _ tb (by simpa only [t38,th0] using row_high (T U L) L 38 hT h38L)
    have r38 : R U L 38=9 := by simpa only [R,t38,tl38,th39] using row_ng (T U L) L 38 hT h38L hcT
    have rh39 : carry (R U L) (L-39)=0 := nine_high_zero _ rb (by simpa only [r38,rh0] using row_high (R U L) L 38 hR h38L)
    have q38 : Q U L 38=9 := by simpa only [Q,r38,rl38,rh39] using row_ng (R U L) L 38 hR h38L hcR
    have bn36 : nextColumns (Q U L) L 36=1 := b36.trans q36one
    exact future_one_six_excludes_nine (Q U L) L 36 hQ hB h38L hcQ hcB hcC hsmall q36one ql36 bn36 bl36 cl36 q6 q38
  have no189 : U 37=18 → Q U L 37≠9 := by
    intro u18 q9
    obtain ⟨t16,_r14,uh0,th1,rh1⟩ := select_eighteen_nine _ _ _ _ _ _ _ rows12 u18 q9
    obtain ⟨_p38,u38⟩ := atnext u18 uh0
    have ul38 : carry U 38=1 := by rw [row_low U 37,u18,ul37]
    have tl38 : carry (T U L) 38=1 := by rw [row_low (T U L) 37,t16,tl37]
    have uh39 : carry U (L-39)=0 := nine_high_zero _ ub (by simpa only [u38,uh0] using row_high U L 38 hU h38L)
    have t38 : T U L 38=9 := by simpa only [T,u38,ul38,uh39] using row_ng U L 38 hU h38L hcU
    have th39 : carry (T U L) (L-39)=1 := nine_high_one _ tb (by simpa only [t38,th1] using row_high (T U L) L 38 hT h38L)
    have r38 : R U L 38=0 := by simpa only [R,t38,tl38,th39] using row_ng (T U L) L 38 hT h38L hcT
    exact zero_high_one_impossible _ rb (by simpa only [r38,rh1] using row_high (R U L) L 38 hR h38L)
  exact ⟨v39,l41,pport,pcases,a37,al38,pl38,no6,no189,prune_rows _ _ _ _ _ _ _ rows12 no6 no189⟩

#print axioms same_u26_one_zero_return_one36_ten_rows37
end P196.Research.SeventeenOneU26OneTenRows37
