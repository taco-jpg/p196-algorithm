import SeventeenOneU26OneZero35Transitions36
namespace P196.Research.SeventeenOneU26OneOne36High37
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneZero35Transitions36
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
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

private theorem finite_rows : ∀ (u : Fin 19) (a b c : Fin 2),
    let t := u.val%10+(u.val+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    let q := r%10+(r+c.val)%10
    9≤u.val → (u.val+a.val)/10=1 → (t+b.val)/10=1 → (r+c.val)/10=1 →
    q≠2 → q≠7 → q≠11 → Rows12 u.val t r q a.val b.val c.val := by
  unfold Rows12
  decide

private theorem actual_rows (u t r q a b c : Nat)
    (hu : u≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hl : 9≤u)
    (hU : (u+a)/10=1) (hT : (t+b)/10=1) (hR : (r+c)/10=1)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) (q2 : q≠2) (q7 : q≠7) (q11 : q≠11) :
    Rows12 u t r q a b c := by
  subst t r q
  exact finite_rows ⟨u,Nat.lt_succ_of_le hu⟩ ⟨a,Nat.lt_succ_of_le ha⟩
    ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ hl hU hT hR q2 q7 q11

private theorem large_of_rows (u t r q a b c : Nat) (h : Rows12 u t r q a b c) :
    u=17 ∨ u=18 := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first | exact Or.inl h.1 | exact Or.inr h.1

private theorem same_incoming_port (p u : Nat) (hp : p≤9)
    (hu : u=17 ∨ u=18) (he : u=(p+1)%10+9) :
    p+10=u ∧ (p=7 ∨ p=8) := by
  have hn : p≠9 := by
    intro h
    rw [h] at he
    rcases hu with h17 | h18 <;> omega
  have hs : p+1<10 := by omega
  rw [Nat.mod_eq_of_lt hs] at he
  constructor
  · omega
  · rcases hu with h17 | h18
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

private theorem zero_seven_eight_transfer (a low alpha beta delta p : Nat)
    (hp : p=7 ∨ p=8) (h : CarryTransfer 0 a low alpha beta delta p) :
    a=p+9*beta ∧ low=beta := by
  rcases h with h | h | h
  · exact ⟨by simpa only [Nat.add_zero] using h.1,h.2⟩
  · have he := h.2.2.2.2.2
    omega
  · have he := h.2.2.2.2.2
    rcases hp with p7 | p8 <;> omega

theorem same_u26_one_zero_return_one36_high37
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
    ((U 37=17 ∧ T U L 37=14 ∧ R U L 37=9 ∧ Q U L 37=9 ∧ carry U (L-38)=0 ∧ carry (T U L) (L-38)=0 ∧ carry (R U L) (L-38)=1) ∨
      (U 37=17 ∧ T U L 37=14 ∧ R U L 37=10 ∧ Q U L 37=0 ∧ carry U (L-38)=0 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=0) ∨
      (U 37=17 ∧ T U L 37=14 ∧ R U L 37=10 ∧ Q U L 37=1 ∧ carry U (L-38)=0 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=1) ∨
      (U 37=17 ∧ T U L 37=15 ∧ R U L 37=11 ∧ Q U L 37=3 ∧ carry U (L-38)=1 ∧ carry (T U L) (L-38)=0 ∧ carry (R U L) (L-38)=1) ∨
      (U 37=17 ∧ T U L 37=15 ∧ R U L 37=12 ∧ Q U L 37=4 ∧ carry U (L-38)=1 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=0) ∨
      (U 37=17 ∧ T U L 37=15 ∧ R U L 37=12 ∧ Q U L 37=5 ∧ carry U (L-38)=1 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=1) ∨
      (U 37=18 ∧ T U L 37=16 ∧ R U L 37=13 ∧ Q U L 37=6 ∧ carry U (L-38)=0 ∧ carry (T U L) (L-38)=0 ∧ carry (R U L) (L-38)=0) ∨
      (U 37=18 ∧ T U L 37=16 ∧ R U L 37=14 ∧ Q U L 37=8 ∧ carry U (L-38)=0 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=0) ∨
      (U 37=18 ∧ T U L 37=16 ∧ R U L 37=14 ∧ Q U L 37=9 ∧ carry U (L-38)=0 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=1) ∨
      (U 37=18 ∧ T U L 37=17 ∧ R U L 37=15 ∧ Q U L 37=10 ∧ carry U (L-38)=1 ∧ carry (T U L) (L-38)=0 ∧ carry (R U L) (L-38)=0) ∨
      (U 37=18 ∧ T U L 37=17 ∧ R U L 37=16 ∧ Q U L 37=12 ∧ carry U (L-38)=1 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=0) ∨
      (U 37=18 ∧ T U L 37=17 ∧ R U L 37=16 ∧ Q U L 37=13 ∧ carry U (L-38)=1 ∧ carry (T U L) (L-38)=1 ∧ carry (R U L) (L-38)=1)) := by
  intro u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one
  obtain ⟨_v37,_l39,_p35,_a35,_al36,_t35,_r35,_qc,returns,_exits⟩ :=
    same_u26_one_nine_zero_return_or_exit36 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p31 u32 q32 u33 u35
  obtain ⟨v38,_l40,p36,a36,al37,pl37,ph37,_u36,_t36,_r36,qeq36,_qb36,
    ul37,tl37,rl37,uh37,th37,_ql36,_b36,_bl36,_cl36,future37⟩ := returns q35zero
  have h37V : 37<V := by omega
  have h37W : 37<W := by omega
  have h37L : 37<L := by omega
  have h37P : 37<W+1 := by omega
  have rh37 : carry (R U L) (L-37)=1 := qeq36.symm.trans q36one
  have pbound : P 37≤9 := by
    have he := row_high P W 37 hP h37W
    rw [ph37] at he
    omega
  have pe : U 37=(P 37+1)%10+9 := by
    have he := row_grow P W 36 hP h37W hGrowP
    rw [hPU 37 h37P,p36,pl37,ph37] at he
    exact he
  have lower : 9≤U 37 := by omega
  have ab := row_bit U L (L-38) hU (Nat.sub_le _ _)
  have bb := row_bit (T U L) L (L-38) hT (Nat.sub_le _ _)
  have cb := row_bit (R U L) L (L-38) hR (Nat.sub_le _ _)
  have uh : (U 37+carry U (L-38))/10=1 := by
    simpa only [uh37] using (row_high U L 37 hU h37L).symm
  have th : (T U L 37+carry (T U L) (L-38))/10=1 := by
    simpa only [th37] using (row_high (T U L) L 37 hT h37L).symm
  have rh : (R U L 37+carry (R U L) (L-38))/10=1 := by
    simpa only [rh37] using (row_high (R U L) L 37 hR h37L).symm
  have et : T U L 37=U 37%10+(U 37+carry U (L-38))%10 := by
    simpa only [T,ul37,Nat.add_zero] using row_ng U L 37 hU h37L hcU
  have er : R U L 37=(T U L 37+1)%10+(T U L 37+carry (T U L) (L-38))%10 := by
    simpa only [R,tl37] using row_ng (T U L) L 37 hT h37L hcT
  have eq : Q U L 37=R U L 37%10+(R U L 37+carry (R U L) (L-38))%10 := by
    simpa only [Q,rl37,Nat.add_zero] using row_ng (R U L) L 37 hR h37L hcR
  have future := future37 q36one
  have rows := actual_rows _ _ _ _ _ _ _ (hU.2.2.1 37 h37L) ab bb cb lower uh th rh et er eq
    future.1 future.2.1 future.2.2.1
  have large := large_of_rows _ _ _ _ _ _ _ rows
  obtain ⟨pport,pcases⟩ := same_incoming_port _ _ pbound large pe
  have mat : Matched A V 36 0 := ⟨by simpa only [Nat.zero_add] using a36,al37⟩
  have tr := same_matched_ancestor_transfer A P V 36 0 hA h37V hGrowA hAP (by decide) mat
  obtain ⟨a37,al38⟩ := zero_seven_eight_transfer _ _ _ _ _ _ pcases tr
  have v39 : 39≤V := by
    have hi := matched_successor_interior A V 37 h37V hA0 hGrowA al38
    omega
  have l41 : 41≤L := by omega
  have pl38 : carry P 38=0 := by
    rw [row_low P 37,pl37]
    rcases pcases with p7 | p8
    · rw [p7]
    · rw [p8]
  exact ⟨v39,l41,pport,pcases,a37,al38,pl38,rows⟩

#print axioms same_u26_one_zero_return_one36_high37
end P196.Research.SeventeenOneU26OneOne36High37
