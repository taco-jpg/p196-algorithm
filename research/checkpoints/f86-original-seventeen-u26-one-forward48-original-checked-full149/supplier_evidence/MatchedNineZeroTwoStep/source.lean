import ComplementaryNineSevenPorts
namespace P196.Research.MatchedNineZeroTwoStep
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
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

private theorem base_nine_transfer_scalar (a alpha beta delta p : Nat)
    (hA : a ≤ 18) (hAlpha : alpha ≤ 1) (hDelta : delta ≤ 1)
    (hCurrent : alpha = (9 + 9 * alpha + beta) / 10)
    (hBack : beta = (a + delta) / 10)
    (hP : p = (a + alpha) % 10 + (9 + 9 * alpha + beta) % 10) :
    CarryTransfer 9 a ((a + alpha) / 10) alpha beta delta p := by
  have ac : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by omega
  have xc : alpha = 0 ∨ alpha = 1 := by omega
  have dc : delta = 0 ∨ delta = 1 := by omega
  rcases ac with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases xc with hX | hX <;> rcases dc with hD | hD <;>
    subst a alpha delta beta p <;> first | decide | (unfold CarryTransfer; omega)

private theorem nine_high_one (a : Nat) (ha : a≤1) (hh : 1=(9+a)/10) : a=1 := by omega
private theorem nine_high_zero (a : Nat) (ha : a≤1) (hh : 0=(9+a)/10) : a=0 := by omega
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

private theorem bit_small (a : Nat) (ha : a≤1) : a<10 := by omega
private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

private theorem base_nine_eight (a low alpha beta delta : Nat)
    (hd : delta≤1) (hb : beta=(a+delta)/10)
    (ht : CarryTransfer 9 a low alpha beta delta 8) :
    a=9 ∧ low=1 ∧ beta=0 ∧ delta=0 := by
  rcases ht with h | h | h
  · obtain ⟨he,_⟩ := h
    omega
  · exact ⟨h.1,h.2.2.2.2.1,h.2.2.1,h.2.2.2.1⟩
  · have he := h.2.2.2.2.2
    omega

private def Rows18 (t r q a b c : Nat) : Prop :=
      (t=16 ∧ r=13 ∧ q=6 ∧ a=0 ∧ b=0 ∧ c=0) ∨
      (t=16 ∧ r=13 ∧ q=7 ∧ a=0 ∧ b=0 ∧ c=1) ∨
      (t=16 ∧ r=14 ∧ q=8 ∧ a=0 ∧ b=1 ∧ c=0) ∨
      (t=16 ∧ r=14 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=1) ∨
      (t=17 ∧ r=15 ∧ q=10 ∧ a=1 ∧ b=0 ∧ c=0) ∨
      (t=17 ∧ r=15 ∧ q=11 ∧ a=1 ∧ b=0 ∧ c=1) ∨
      (t=17 ∧ r=16 ∧ q=12 ∧ a=1 ∧ b=1 ∧ c=0) ∨
      (t=17 ∧ r=16 ∧ q=13 ∧ a=1 ∧ b=1 ∧ c=1)

private theorem finite_eighteen_rows : ∀ (a b c : Fin 2),
    let t := 18%10+(18+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    let q := r%10+(r+c.val)%10
    Rows18 t r q a.val b.val c.val := by
  unfold Rows18
  decide

private theorem eighteen_rows (t r q a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (et : t=18%10+(18+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : Rows18 t r q a b c := by
  subst t r q
  exact finite_eighteen_rows ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩

theorem matched_nine_zero_return_or_exit
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W=V+1) (hLW : L=W+1) (hi : i<V)
    (hAg : carry A V=1) (hPg : carry P W=1)
    (hAP : ∀ j, j<V+1 → nextColumns A V j=P j)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hA0 : A 0=9) (hAi : A i=9*carry A (V-i))
    (hAl : carry A (i+1)=carry A (V-i)) (hPi : P i=9)
    (hPl : carry P (i+1)=1) (hPh : carry P (W-(i+1))=0)
    (hU0 : carry U L=0) (hT0 : carry (T U L) L=0) (hR0 : carry (R U L) L=0)
    (hUl : carry U (i+1)=0) (hTl : carry (T U L) (i+1)=1)
    (hRl : carry (R U L) (i+1)=0)
    (hUh : carry U (L-(i+1))=1) (hTh : carry (T U L) (L-(i+1))=1)
    (_hRh : carry (R U L) (L-(i+1))=0) (hUn : U (i+1)=9) :
    i+2<V ∧ P (i+1)=9 ∧ A (i+1)=9+9*carry A (V-(i+1)) ∧
    carry A (i+2)=carry A (V-(i+1)) ∧
    T U L (i+1)=9 ∧ R U L (i+1)=0 ∧
    (Q U L (i+1)=0 ∨ Q U L (i+1)=1) ∧
    (Q U L (i+1)=0 →
      i+3<V ∧ P (i+2)=9 ∧ A (i+2)=9*carry A (V-(i+2)) ∧
      carry A (i+3)=carry A (V-(i+2)) ∧
      carry P (i+3)=1 ∧ carry P (W-(i+3))=0 ∧
      U (i+2)=9 ∧ T U L (i+2)=9 ∧ R U L (i+2)=0 ∧
      Q U L (i+2)=carry (R U L) (L-(i+3)) ∧ Q U L (i+2)≤1 ∧
      carry U (i+3)=0 ∧ carry (T U L) (i+3)=1 ∧ carry (R U L) (i+3)=0 ∧
      carry U (L-(i+3))=1 ∧ carry (T U L) (L-(i+3))=1) ∧
    (Q U L (i+1)=1 →
      P (i+2)=8 ∧ A (i+2)=9 ∧ carry A (i+3)=1 ∧
      carry A (V-(i+2))=0 ∧ carry A (V-(i+3))=0 ∧
      carry P (i+3)=0 ∧ carry P (W-(i+3))≤1 ∧ U (i+2)=18 ∧
      ((T U L (i+2)=16 ∧ R U L (i+2)=13 ∧ Q U L (i+2)=6 ∧ carry U (L-(i+3))=0 ∧ carry (T U L) (L-(i+3))=0 ∧ carry (R U L) (L-(i+3))=0) ∨
      (T U L (i+2)=16 ∧ R U L (i+2)=13 ∧ Q U L (i+2)=7 ∧ carry U (L-(i+3))=0 ∧ carry (T U L) (L-(i+3))=0 ∧ carry (R U L) (L-(i+3))=1) ∨
      (T U L (i+2)=16 ∧ R U L (i+2)=14 ∧ Q U L (i+2)=8 ∧ carry U (L-(i+3))=0 ∧ carry (T U L) (L-(i+3))=1 ∧ carry (R U L) (L-(i+3))=0) ∨
      (T U L (i+2)=16 ∧ R U L (i+2)=14 ∧ Q U L (i+2)=9 ∧ carry U (L-(i+3))=0 ∧ carry (T U L) (L-(i+3))=1 ∧ carry (R U L) (L-(i+3))=1) ∨
      (T U L (i+2)=17 ∧ R U L (i+2)=15 ∧ Q U L (i+2)=10 ∧ carry U (L-(i+3))=1 ∧ carry (T U L) (L-(i+3))=0 ∧ carry (R U L) (L-(i+3))=0) ∨
      (T U L (i+2)=17 ∧ R U L (i+2)=15 ∧ Q U L (i+2)=11 ∧ carry U (L-(i+3))=1 ∧ carry (T U L) (L-(i+3))=0 ∧ carry (R U L) (L-(i+3))=1) ∨
      (T U L (i+2)=17 ∧ R U L (i+2)=16 ∧ Q U L (i+2)=12 ∧ carry U (L-(i+3))=1 ∧ carry (T U L) (L-(i+3))=1 ∧ carry (R U L) (L-(i+3))=0) ∨
      (T U L (i+2)=17 ∧ R U L (i+2)=16 ∧ Q U L (i+2)=13 ∧ carry U (L-(i+3))=1 ∧ carry (T U L) (L-(i+3))=1 ∧ carry (R U L) (L-(i+3))=1))) := by
  have hi1A : i+1<V := matched_successor_interior A V i hi hA0 hAg hAl
  have hi1W : i+1<W := by omega
  have hi1L : i+1<L := by omega
  have pb : 0=(P (i+1)+carry P (W-(i+2)))/10 := by
    simpa only [Nat.add_assoc,hPh] using row_high P W (i+1) hP hi1W
  have pe : 9=(P (i+1)+1)%10+9 := by
    have he := row_grow P W i hP hi1W hPg
    rw [hPU (i+1) (by omega),hUn,hPi,hPl,hPh] at he
    exact he
  have pn : P (i+1)=9 := nine_port _ (small_p _ _ pb) pe
  have mat : Matched A V i 0 := ⟨by simpa only [Nat.zero_add] using hAi,hAl⟩
  have tr := same_matched_ancestor_transfer A P V i 0 hA hi1A hAg hAP (by decide) mat
  rw [pn] at tr
  obtain ⟨an,al2⟩ := zero_nine_transfer _ _ _ _ _ tr
  have hi2A : i+2<V := by
    simpa only [Nat.add_assoc] using matched_successor_interior A V (i+1) hi1A hA0 hAg al2
  have hi2W : i+2<W := by omega
  have hi2L : i+2<L := by omega
  have ub2 := row_bit U L (L-(i+2)) hU (Nat.sub_le _ _)
  have tb2 := row_bit (T U L) L (L-(i+2)) hT (Nat.sub_le _ _)
  have rb2 := row_bit (R U L) L (L-(i+2)) hR (Nat.sub_le _ _)
  have uh2 : carry U (L-(i+2))=1 := by
    have he : 1=(9+carry U (L-(i+2)))/10 := by
      simpa only [Nat.add_assoc,hUn,hUh] using row_high U L (i+1) hU hi1L
    exact nine_high_one _ ub2 he
  have tn : T U L (i+1)=9 := by
    simpa only [T,Nat.add_assoc,hUn,hUl,uh2] using row_ng U L (i+1) hU hi1L hU0
  have th2 : carry (T U L) (L-(i+2))=1 := by
    have he : 1=(9+carry (T U L) (L-(i+2)))/10 := by
      simpa only [Nat.add_assoc,tn,hTh] using row_high (T U L) L (i+1) hT hi1L
    exact nine_high_one _ tb2 he
  have rn : R U L (i+1)=0 := by
    simpa only [R,Nat.add_assoc,tn,hTl,th2] using row_ng (T U L) L (i+1) hT hi1L hT0
  have qn : Q U L (i+1)=carry (R U L) (L-(i+2)) := by
    have he := row_ng (R U L) L (i+1) hR hi1L hR0
    simp only [Nat.add_assoc,rn,hRl,Nat.zero_add,Nat.reduceMod] at he
    rw [Nat.mod_eq_of_lt (bit_small _ rb2)] at he
    exact he
  have qc : Q U L (i+1)=0 ∨ Q U L (i+1)=1 := by
    rw [qn];exact bit_cases _ rb2
  have pl2 : carry P (i+2)=1 := by
    simpa only [Nat.add_assoc,pn,hPl] using row_low P (i+1)
  have ph2 : carry P (W-(i+2))=0 := by
    have he : 0=(9+carry P (W-(i+2)))/10 := by
      simpa only [Nat.add_assoc,pn,hPh] using row_high P W (i+1) hP hi1W
    exact nine_high_zero _ (row_bit P W (W-(i+2)) hP (Nat.sub_le _ _)) he
  have pb2 : 0=(P (i+2)+carry P (W-(i+3)))/10 := by
    simpa only [Nat.add_assoc,ph2] using row_high P W (i+2) hP hi2W
  have pe2 : U (i+2)=(P (i+2)+1)%10+9 := by
    have he := row_grow P W (i+1) hP hi2W hPg
    simp only [Nat.add_assoc] at he
    rw [hPU (i+2) (by omega),pn,pl2,ph2] at he
    exact he
  have ab2 : carry A (V-(i+2))=(A (i+2)+carry A (V-(i+3)))/10 := by
    simpa only [Nat.add_assoc] using row_high A V (i+2) hA hi2A
  have ac1 : carry A (V-(i+1))=(9+9*carry A (V-(i+1))+carry A (V-(i+2)))/10 := by
    simpa only [Nat.add_assoc,an] using row_high A V (i+1) hA hi1A
  have ae2 : P (i+2)=(A (i+2)+carry A (V-(i+1)))%10+
      (9+9*carry A (V-(i+1))+carry A (V-(i+2)))%10 := by
    have he := row_grow A V (i+1) hA hi2A hAg
    simp only [Nat.add_assoc] at he
    rw [hAP (i+2) (by omega),al2,an] at he
    exact he
  have tr2 := base_nine_transfer_scalar (A (i+2)) (carry A (V-(i+1)))
    (carry A (V-(i+2))) (carry A (V-(i+3))) (P (i+2)) (hA.2.2.1 (i+2) hi2A)
    (row_bit A V (V-(i+1)) hA (Nat.sub_le _ _))
    (row_bit A V (V-(i+3)) hA (Nat.sub_le _ _)) ac1 ab2 ae2
  have al3 : carry A (i+3)=(A (i+2)+carry A (V-(i+1)))/10 := by
    simpa only [Nat.add_assoc,al2] using row_low A (i+2)
  rw [←al3] at tr2
  have pc := base_nine_small (A (i+2)) (carry A (i+3)) (carry A (V-(i+1)))
    (carry A (V-(i+2))) (carry A (V-(i+3))) (P (i+2)) (hA.2.2.1 (i+2) hi2A)
    (row_bit A V (V-(i+3)) hA (Nat.sub_le _ _)) ab2 (small_p _ _ pb2) tr2
  have ul2 : carry U (i+2)=0 := by simpa only [Nat.add_assoc,hUn,hUl] using row_low U (i+1)
  have tl2 : carry (T U L) (i+2)=1 := by simpa only [Nat.add_assoc,tn,hTl] using row_low (T U L) (i+1)
  have rl2 : carry (R U L) (i+2)=0 := by simpa only [Nat.add_assoc,rn,hRl] using row_low (R U L) (i+1)
  have ub3 := row_bit U L (L-(i+3)) hU (Nat.sub_le _ _)
  have tb3 := row_bit (T U L) L (L-(i+3)) hT (Nat.sub_le _ _)
  have rb3 := row_bit (R U L) L (L-(i+3)) hR (Nat.sub_le _ _)
  refine ⟨hi2A,pn,an,al2,tn,rn,qc,?_,?_⟩
  · intro qzero
    have rh2 : carry (R U L) (L-(i+2))=0 := qn.symm.trans qzero
    have normal : P (i+2)=9 ∧ A (i+2)=9*carry A (V-(i+2)) ∧
        carry A (i+3)=carry A (V-(i+2)) := by
      rcases pc with p8 | p9
      · have u18 : U (i+2)=18 := by simpa only [p8] using pe2
        have et : T U L (i+2)=18%10+(18+carry U (L-(i+3)))%10 := by
          simpa only [T,Nat.add_assoc,u18,ul2,Nat.add_zero] using row_ng U L (i+2) hU hi2L hU0
        have er : R U L (i+2)=(T U L (i+2)+1)%10+(T U L (i+2)+carry (T U L) (L-(i+3)))%10 := by
          simpa only [R,Nat.add_assoc,tl2] using row_ng (T U L) L (i+2) hT hi2L hT0
        have rh : (R U L (i+2)+carry (R U L) (L-(i+3)))/10=0 := by
          simpa only [Nat.add_assoc,rh2] using (row_high (R U L) L (i+2) hR hi2L).symm
        exact False.elim (eighteen_r_zero_impossible _ _ _ _ _ ub3 tb3 rb3 et er rh)
      · exact p9
    obtain ⟨p2,a2,al3m⟩ := normal
    have hi3A : i+3<V := by
      simpa only [Nat.add_assoc] using matched_successor_interior A V (i+2) hi2A hA0 hAg al3m
    have pl3 : carry P (i+3)=1 := by simpa only [Nat.add_assoc,p2,pl2] using row_low P (i+2)
    have ph3 : carry P (W-(i+3))=0 := by
      have he : 0=(9+carry P (W-(i+3)))/10 := by
        simpa only [Nat.add_assoc,p2,ph2] using row_high P W (i+2) hP hi2W
      exact nine_high_zero _ (row_bit P W (W-(i+3)) hP (Nat.sub_le _ _)) he
    have u2 : U (i+2)=9 := by simpa only [p2] using pe2
    have uh3 : carry U (L-(i+3))=1 := by
      have he : 1=(9+carry U (L-(i+3)))/10 := by
        simpa only [Nat.add_assoc,u2,uh2] using row_high U L (i+2) hU hi2L
      exact nine_high_one _ ub3 he
    have t2 : T U L (i+2)=9 := by
      simpa only [T,Nat.add_assoc,u2,ul2,uh3] using row_ng U L (i+2) hU hi2L hU0
    have th3 : carry (T U L) (L-(i+3))=1 := by
      have he : 1=(9+carry (T U L) (L-(i+3)))/10 := by
        simpa only [Nat.add_assoc,t2,th2] using row_high (T U L) L (i+2) hT hi2L
      exact nine_high_one _ tb3 he
    have r2 : R U L (i+2)=0 := by
      simpa only [R,Nat.add_assoc,t2,tl2,th3] using row_ng (T U L) L (i+2) hT hi2L hT0
    have q2 : Q U L (i+2)=carry (R U L) (L-(i+3)) := by
      have he := row_ng (R U L) L (i+2) hR hi2L hR0
      simp only [Nat.add_assoc,r2,rl2,Nat.zero_add,Nat.reduceMod] at he
      rw [Nat.mod_eq_of_lt (bit_small _ rb3)] at he
      exact he
    have qb : Q U L (i+2)≤1 := by rw [q2];exact rb3
    have ul3 : carry U (i+3)=0 := by simpa only [Nat.add_assoc,u2,ul2] using row_low U (i+2)
    have tl3 : carry (T U L) (i+3)=1 := by simpa only [Nat.add_assoc,t2,tl2] using row_low (T U L) (i+2)
    have rl3 : carry (R U L) (i+3)=0 := by simpa only [Nat.add_assoc,r2,rl2] using row_low (R U L) (i+2)
    exact ⟨hi3A,p2,a2,al3m,pl3,ph3,u2,t2,r2,q2,qb,ul3,tl3,rl3,uh3,th3⟩
  · intro qone
    have rh2 : carry (R U L) (L-(i+2))=1 := qn.symm.trans qone
    have p2 : P (i+2)=8 := by
      rcases pc with p8 | p9
      · exact p8
      · have u2 : U (i+2)=9 := by simpa only [p9.1] using pe2
        have uh3 : carry U (L-(i+3))=1 := by
          have he : 1=(9+carry U (L-(i+3)))/10 := by
            simpa only [Nat.add_assoc,u2,uh2] using row_high U L (i+2) hU hi2L
          exact nine_high_one _ ub3 he
        have t2 : T U L (i+2)=9 := by
          simpa only [T,Nat.add_assoc,u2,ul2,uh3] using row_ng U L (i+2) hU hi2L hU0
        have th3 : carry (T U L) (L-(i+3))=1 := by
          have he : 1=(9+carry (T U L) (L-(i+3)))/10 := by
            simpa only [Nat.add_assoc,t2,th2] using row_high (T U L) L (i+2) hT hi2L
          exact nine_high_one _ tb3 he
        have r2 : R U L (i+2)=0 := by
          simpa only [R,Nat.add_assoc,t2,tl2,th3] using row_ng (T U L) L (i+2) hT hi2L hT0
        have he : 1=carry (R U L) (L-(i+3))/10 := by
          simpa only [Nat.add_assoc,rh2,r2,Nat.zero_add] using row_high (R U L) L (i+2) hR hi2L
        have hz := Nat.div_eq_of_lt (bit_small _ rb3)
        exact False.elim (by omega)
    have tr8 := tr2
    rw [p2] at tr8
    obtain ⟨a2,al3v,ah2,ah3⟩ := base_nine_eight _ _ _ _ _
      (row_bit A V (V-(i+3)) hA (Nat.sub_le _ _)) ab2 tr8
    have pl3 : carry P (i+3)=0 := by simpa only [Nat.add_assoc,p2,pl2] using row_low P (i+2)
    have ph3 : carry P (W-(i+3))≤1 := row_bit P W (W-(i+3)) hP (Nat.sub_le _ _)
    have u2 : U (i+2)=18 := by simpa only [p2] using pe2
    have et : T U L (i+2)=18%10+(18+carry U (L-(i+3)))%10 := by
      simpa only [T,Nat.add_assoc,u2,ul2,Nat.add_zero] using row_ng U L (i+2) hU hi2L hU0
    have er : R U L (i+2)=(T U L (i+2)+1)%10+(T U L (i+2)+carry (T U L) (L-(i+3)))%10 := by
      simpa only [R,Nat.add_assoc,tl2] using row_ng (T U L) L (i+2) hT hi2L hT0
    have eq : Q U L (i+2)=R U L (i+2)%10+(R U L (i+2)+carry (R U L) (L-(i+3)))%10 := by
      simpa only [Q,Nat.add_assoc,rl2,Nat.add_zero] using row_ng (R U L) L (i+2) hR hi2L hR0
    have row := eighteen_rows _ _ _ _ _ _ ub3 tb3 rb3 et er eq
    exact ⟨p2,a2,al3v,ah2,ah3,pl3,ph3,u2,row⟩

#print axioms matched_nine_zero_return_or_exit
end P196.Research.MatchedNineZeroTwoStep
