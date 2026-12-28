import NormalOneFourteenCompletePorts
namespace P196.Research.FrameHighExitNext
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NormalOneFourteenExit P196.Research.NormalOneFourteenCompletePorts
open P196.Research.UniformOneBoundary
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

def HighExitBad (m n : Nat) : Prop :=
  (m = 14 ∧ (n = 3 ∨ n = 8 ∨ n = 12 ∨ n = 17)) ∨
  (m = 15 ∧ (n = 2 ∨ n = 7 ∨ n = 11 ∨ n = 16)) ∨
  (m = 16 ∧ (n = 1 ∨ n = 6 ∨ n = 10 ∨ n = 15))

private theorem bad_high_exit_to_B (m n a y : Nat)
    (hbad : HighExitBad m n) (ha : a ≤ 1)
    (hy : y = (n + 1) % 10 + (m + (n + a) / 10) % 10) :
    y = 8 ∨ y = 13 := by
  have aa : a = 0 ∨ a = 1 := by clear hbad hy; omega
  rcases hbad with ⟨rfl,hn⟩ | ⟨rfl,hn⟩ | ⟨rfl,hn⟩ <;>
    rcases hn with rfl | rfl | rfl | rfl <;>
    rcases aa with rfl | rfl <;> subst y <;> simp

private theorem bad_B_zero_lower_contradiction (b x low y z d : Nat)
    (hb : b = 8 ∨ b = 13) (hx : x ≤ 1) (hlow : low ≤ 1) (hy : y ≤ 1)
    (hz : z = b % 10 + (b + x) % 10)
    (hd : d = (z + low) % 10 + (z + y) % 10) (hs : d ≤ 9) : False := by
  have xx : x = 0 ∨ x = 1 := by clear hb hlow hy hz hd hs; omega
  have ll : low = 0 ∨ low = 1 := by clear hb hx hy hz hd hs xx; omega
  have yy : y = 0 ∨ y = 1 := by clear hb hx hlow hz hd hs xx ll; omega
  rcases hb with rfl | rfl <;> rcases xx with rfl | rfl <;>
    rcases ll with rfl | rfl <;> rcases yy with rfl | rfl <;>
    subst z d <;> simp at hs

theorem frame_high_exit_next_restrictions
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 2 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : Frame q L i) :
    ¬ HighExitBad (q (i + 1)) (q (i + 2)) := by
  intro bad
  have mc : q (i + 1) = 14 ∨ q (i + 1) = 15 ∨ q (i + 1) = 16 := by
    rcases bad with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change (∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9) at hsmall
  change q i = 9 ∧ carry q i = 0 ∧ carry q (L - i) = 1 ∧
    B i = 9 ∧ carry B i = 1 ∧ carry C i = 0 at hFrame
  obtain ⟨qi,qli,_qhi,bi,bli,_cli⟩ := hFrame
  have qlNext : carry q (i + 1) = 0 := by rw [row_low q i,qi,qli]
  have qlAfter : carry q (i + 2) = 1 := by
    have e : carry q (i + 2) = (q (i + 1) + 0) / 10 := by
      simpa only [Nat.add_assoc,qlNext] using row_low q (i + 1)
    rcases mc with h | h | h
    · rw [h] at e; exact e
    · rw [h] at e; exact e
    · rw [h] at e; exact e
  have mid : ∀ m a : Nat, (m = 14 ∨ m = 15 ∨ m = 16) → a ≤ 1 →
      (m + a) / 10 = 1 := by intro m a hm ha; omega
  have qhNext : carry q (L - (i + 1)) = 1 := by
    have e := row_high q L (i + 1) hq (by omega)
    have mb := row_bit q L (L - ((i + 1) + 1)) hq (Nat.sub_le _ _)
    rw [mid _ _ mc mb] at e
    exact e
  have bNext : B (i + 1) = q (i + 1) % 10 := by
    have e := row_grow q L i hq (by omega) hg
    simpa only [B,qlNext,qi,qhNext,Nat.add_zero] using e
  have blNext : carry B (i + 1) = 1 := by rw [row_low B i,bi,bli]
  have bSmall : B (i + 1) + 1 < 10 := by
    rcases mc with h | h | h
    · rw [h] at bNext; omega
    · rw [h] at bNext; omega
    · rw [h] at bNext; omega
  have blAfter : carry B (i + 2) = 0 := by
    have e : carry B (i + 2) = (B (i + 1) + 1) / 10 := by
      simpa only [Nat.add_assoc,blNext] using row_low B (i + 1)
    exact e.trans (Nat.div_eq_of_lt bSmall)
  have qhAfter : carry q (L - (i + 2)) =
      (q (i + 2) + carry q (L - (i + 3))) / 10 := by
    simpa only [Nat.add_assoc] using row_high q L (i + 2) hq hi
  have bAfter : B (i + 2) = (q (i + 2) + 1) % 10 +
      (q (i + 1) + (q (i + 2) + carry q (L - (i + 3))) / 10) % 10 := by
    have e : B (i + 2) = (q (i + 2) + carry q (i + 2)) % 10 +
        (q (i + 1) + carry q (L - (i + 2))) % 10 := by
      simpa only [B,Nat.add_assoc] using row_grow q L (i + 1) hq (by omega) hg
    rw [qlAfter,qhAfter] at e
    exact e
  have badB := bad_high_exit_to_B (q (i + 1)) (q (i + 2))
    (carry q (L - (i + 3))) (B (i + 2)) bad
    (row_bit q L (L - (i + 3)) hq (Nat.sub_le _ _)) bAfter
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hB0,if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have cAfter : C (i + 2) = B (i + 2) % 10 +
      (B (i + 2) + carry B ((L + 1) - (i + 3))) % 10 := by
    simpa only [C,Nat.add_assoc,blAfter,Nat.add_zero] using
      row_ng B (L + 1) (i + 2) hB (by omega) hB0
  have dAfter : nextColumns C (L + 1) (i + 2) =
      (C (i + 2) + carry C (i + 2)) % 10 +
      (C (i + 2) + carry C ((L + 1) - (i + 3))) % 10 := by
    simpa only [Nat.add_assoc] using row_ng C (L + 1) (i + 2) hC (by omega) hC0
  exact bad_B_zero_lower_contradiction (B (i + 2))
    (carry B ((L + 1) - (i + 3))) (carry C (i + 2))
    (carry C ((L + 1) - (i + 3))) (C (i + 2))
    (nextColumns C (L + 1) (i + 2)) badB
    (row_bit B (L + 1) ((L + 1) - (i + 3)) hB (Nat.sub_le _ _))
    (row_bit C (L + 1) (i + 2) hC (by omega))
    (row_bit C (L + 1) ((L + 1) - (i + 3)) hC (Nat.sub_le _ _))
    cAfter dAfter (hsmall (i + 2) (by omega))


theorem same_u26_nine_one_fourteen_future_restrictions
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hFourteen : U 29 = 14) :
    ((P 25 = 2 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 4 ∧ Matched A V 29 0 ∧
    carry U 30 = 1 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    FourteenNextValues (Q U L 29) (U 30) ∧
    ((32 ≤ V ∧ 34 ≤ L ∧ P 30 ≤ 7 ∧ U 30 = P 30 + 4 ∧
      carry P (W - 30) = 0 ∧ Matched A V 30 (P 30)) ∨
     (Q U L 29 = 14 ∧ P 30 = 10 ∧ U 30 = 5 ∧ A 30 = 9 ∧
      carry A (V - 29) = 0 ∧ carry A (V - 30) = 1 ∧ carry A (V - 31) = 1 ∧
      carry A 31 = 0 ∧ carry P (W - 30) = 1))) ∧
    32 ≤ V ∧ 34 ≤ L ∧ FourteenAncestorRows (Q U L 29) (P 30)) ∧
    ¬ HighExitBad (Q U L 29) (Q U L 30) := by
  have previous := same_u26_nine_one_fourteen_complete_ports A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hFourteen
  refine ⟨previous,?_⟩
  have l34 := previous.2.2.1
  obtain ⟨_v30,_l32,_p28,_a29,state28,_cases,_ports⟩ :=
    same_u26_nine_u28_one_complete_successor A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne
  have frame28 : Frame (Q U L) L 28 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,frame⟩ := state28
    exact frame
  exact frame_high_exit_next_restrictions (Q U L) L 28 hQ hB (by omega)
    hcQ hcB hcC hsmall frame28

#print axioms frame_high_exit_next_restrictions
#print axioms same_u26_nine_one_fourteen_future_restrictions
end P196.Research.FrameHighExitNext
