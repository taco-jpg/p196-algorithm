import NormalSixteenNineReturn
import ComplementaryFutureNineEighteenNine

namespace P196.Research.NormalSixteenEighteenNineExclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
open P196.Research.UpperMismatchOneSuccessor P196.Research.UniformNineEntry
open P196.Research.NormalMatchedOneSuccessor P196.Research.UniformOneBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

open P196.Research.NormalSixteenExit

open P196.Research.NormalSixteenZeroCutExclusion

open P196.Research.NormalSixteenLowerWrapSuccessor
open P196.Research.ComplementaryFutureNineStep
open P196.Research.NormalSixteenComplementaryEntry

open P196.Research.NormalSixteenEighteenFilter

open P196.Research.NormalSixteenTerminalRoom

open P196.Research.NormalSixteenNineFilter

open P196.Research.NormalSixteenNextAncestor

open P196.Research.NormalSixteenNineReturn
open P196.Research.ComplementaryFutureNineEighteenNine

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem current_nine_port (t r q a b c : Nat)
    (h : NineNextRows 9 t r q a b c) :
    t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0 := by
  unfold NineNextRows at h
  omega

private theorem selected_eighteen_row (u t r a b c : Nat)
    (h : NineReturnRows u t r 18 a b c) :
    u = 6 ∧ t = 14 ∧ r = 8 ∧ a = 1 ∧ b = 0 ∧ c = 1 := by
  unfold NineReturnRows at h
  omega

private theorem nine_after_fourteen_scalar (t r b c : Nat)
    (_ht : t ≤ 18) (_hr : r ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hTh : (t + b) / 10 = 0) (hRh : (r + c) / 10 = 1)
    (he : r = (t + 1) % 10 + (t + b) % 10)
    (hq : 9 = r % 10 + (r + c) % 10) :
    (r = 9 ∧ c = 1) ∨ (t = 6 ∧ r = 14 ∧ b = 1 ∧ c = 1) := by
  have rc : (r = 9 ∨ r = 14) ∧ c = 1 := by
    clear _ht hb hTh he
    omega
  rcases rc.1 with r9 | r14
  · exact Or.inl ⟨r9, rc.2⟩
  · have tb : t = 6 ∧ b = 1 := by
      clear _hr hc hRh hq rc
      omega
    exact Or.inr ⟨tb.1, r14, tb.2, rc.2⟩

private theorem high_one_zero_low_not_eighteen (r c : Nat)
    (hr : r ≤ 18) (hc : c ≤ 1) (hRh : (r + c) / 10 = 1) :
    r % 10 + (r + c) % 10 ≠ 18 := by
  omega

private theorem eighteen_small_div (b : Nat) (hb : b ≤ 1) : (18 + b) / 10 = 1 := by
  omega

private theorem opposite_middle_highs_not_eighteen (t r b c : Nat)
    (ht : t ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hTh : (t + b) / 10 = 1) (hRh : (r + c) / 10 = 1)
    (he : r = t % 10 + (t + b) % 10) :
    (r + 1) % 10 + (r + c) % 10 ≠ 18 := by
  have rsmall : r ≤ 17 := by
    clear hc hRh
    omega
  clear ht hb hTh he
  omega

theorem fourteen_eight_eighteen_excludes_next_nine
    (U : Nat → Nat) (L i : Nat)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hi : i + 3 < L)
    (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0)
    (hg : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hqi : Q U L i = 9) (hTn : T U L (i + 1) = 14)
    (hRn : R U L (i + 1) = 8) (hQn : Q U L (i + 1) = 18)
    (hTln : carry (T U L) (i + 1) = 0) (hRln : carry (R U L) (i + 1) = 1)
    (hTh : carry (T U L) (L - (i + 2)) = 0)
    (hRh : carry (R U L) (L - (i + 2)) = 1)
    (hQl : carry (Q U L) i = 1)
    (hBi : nextColumns (Q U L) L i = 0)
    (hBl : carry (nextColumns (Q U L) L) i = 0) :
    Q U L (i + 2) ≠ 9 := by
  intro hNine
  have forced := future_nine_eighteen_nine_forces_eighteen (Q U L) L i
    hQ hB hi hg hB0 hC0 hsmall hqi hQn hNine hQl hBi hBl
  have tl : carry (T U L) (i + 2) = 1 := by
    have he : carry (T U L) (i + 2) = (T U L (i + 1) + carry (T U L) (i + 1)) / 10 := by
      simpa only [Nat.add_assoc] using row_low (T U L) (i + 1)
    rw [hTn, hTln] at he
    exact he
  have rl : carry (R U L) (i + 2) = 0 := by
    have he : carry (R U L) (i + 2) = (R U L (i + 1) + carry (R U L) (i + 1)) / 10 := by
      simpa only [Nat.add_assoc] using row_low (R U L) (i + 1)
    rw [hRn, hRln] at he
    exact he
  have tb := row_bit (T U L) L (L - (i + 3)) hT (Nat.sub_le _ _)
  have rb := row_bit (R U L) L (L - (i + 3)) hR (Nat.sub_le _ _)
  have th : (T U L (i + 2) + carry (T U L) (L - (i + 3))) / 10 = 0 := by
    have he : carry (T U L) (L - (i + 2)) =
        (T U L (i + 2) + carry (T U L) (L - (i + 3))) / 10 := by
      simpa only [Nat.add_assoc] using row_high (T U L) L (i + 2) hT (by omega)
    exact he.symm.trans hTh
  have rh : (R U L (i + 2) + carry (R U L) (L - (i + 3))) / 10 = 1 := by
    have he : carry (R U L) (L - (i + 2)) =
        (R U L (i + 2) + carry (R U L) (L - (i + 3))) / 10 := by
      simpa only [Nat.add_assoc] using row_high (R U L) L (i + 2) hR (by omega)
    exact he.symm.trans hRh
  have er : R U L (i + 2) = (T U L (i + 2) + 1) % 10 +
      (T U L (i + 2) + carry (T U L) (L - (i + 3))) % 10 := by
    have he : R U L (i + 2) = (T U L (i + 2) + carry (T U L) (i + 2)) % 10 +
        (T U L (i + 2) + carry (T U L) (L - (i + 3))) % 10 := by
      simpa only [Nat.add_assoc] using row_ng (T U L) L (i + 2) hT (by omega) hcT
    rw [tl] at he
    exact he
  have eq : Q U L (i + 2) = R U L (i + 2) % 10 +
      (R U L (i + 2) + carry (R U L) (L - (i + 3))) % 10 := by
    have he : Q U L (i + 2) = (R U L (i + 2) + carry (R U L) (i + 2)) % 10 +
        (R U L (i + 2) + carry (R U L) (L - (i + 3))) % 10 := by
      simpa only [Nat.add_assoc] using row_ng (R U L) L (i + 2) hR (by omega) hcR
    simp only [rl, Nat.add_zero] at he
    exact he
  have cases := nine_after_fourteen_scalar _ _ _ _
    (hT.2.2.1 (i + 2) (by omega)) (hR.2.2.1 (i + 2) (by omega)) tb rb th rh er
    (hNine.symm.trans eq)
  rcases cases with ⟨r9, rhNext⟩ | ⟨t6, r14, thNext, rhNext⟩
  · have rlNext : carry (R U L) (i + 3) = 0 := by
      have he : carry (R U L) (i + 3) = (R U L (i + 2) + carry (R U L) (i + 2)) / 10 := by
        simpa only [Nat.add_assoc] using row_low (R U L) (i + 2)
      rw [r9, rl] at he
      exact he
    have rbNext := row_bit (R U L) L (L - (i + 4)) hR (Nat.sub_le _ _)
    have rhNextEq : (R U L (i + 3) + carry (R U L) (L - (i + 4))) / 10 = 1 := by
      have he : carry (R U L) (L - (i + 3)) =
          (R U L (i + 3) + carry (R U L) (L - (i + 4))) / 10 := by
        simpa only [Nat.add_assoc] using row_high (R U L) L (i + 3) hR hi
      exact he.symm.trans rhNext
    have eqNext : Q U L (i + 3) = R U L (i + 3) % 10 +
        (R U L (i + 3) + carry (R U L) (L - (i + 4))) % 10 := by
      have he : Q U L (i + 3) = (R U L (i + 3) + carry (R U L) (i + 3)) % 10 +
          (R U L (i + 3) + carry (R U L) (L - (i + 4))) % 10 := by
        simpa only [Nat.add_assoc] using row_ng (R U L) L (i + 3) hR hi hcR
      simp only [rlNext, Nat.add_zero] at he
      exact he
    exact high_one_zero_low_not_eighteen _ _ (hR.2.2.1 (i + 3) hi) rbNext rhNextEq
      (eqNext.symm.trans forced)
  · have tlNext : carry (T U L) (i + 3) = 0 := by
      have he : carry (T U L) (i + 3) = (T U L (i + 2) + carry (T U L) (i + 2)) / 10 := by
        simpa only [Nat.add_assoc] using row_low (T U L) (i + 2)
      rw [t6, tl] at he
      exact he
    have rlNext : carry (R U L) (i + 3) = 1 := by
      have he : carry (R U L) (i + 3) = (R U L (i + 2) + carry (R U L) (i + 2)) / 10 := by
        simpa only [Nat.add_assoc] using row_low (R U L) (i + 2)
      rw [r14, rl] at he
      exact he
    have tbNext := row_bit (T U L) L (L - (i + 4)) hT (Nat.sub_le _ _)
    have rbNext := row_bit (R U L) L (L - (i + 4)) hR (Nat.sub_le _ _)
    have thNextEq : (T U L (i + 3) + carry (T U L) (L - (i + 4))) / 10 = 1 := by
      have he : carry (T U L) (L - (i + 3)) =
          (T U L (i + 3) + carry (T U L) (L - (i + 4))) / 10 := by
        simpa only [Nat.add_assoc] using row_high (T U L) L (i + 3) hT hi
      exact he.symm.trans thNext
    have rhNextEq : (R U L (i + 3) + carry (R U L) (L - (i + 4))) / 10 = 1 := by
      have he : carry (R U L) (L - (i + 3)) =
          (R U L (i + 3) + carry (R U L) (L - (i + 4))) / 10 := by
        simpa only [Nat.add_assoc] using row_high (R U L) L (i + 3) hR hi
      exact he.symm.trans rhNext
    have erNext : R U L (i + 3) = T U L (i + 3) % 10 +
        (T U L (i + 3) + carry (T U L) (L - (i + 4))) % 10 := by
      have he : R U L (i + 3) = (T U L (i + 3) + carry (T U L) (i + 3)) % 10 +
          (T U L (i + 3) + carry (T U L) (L - (i + 4))) % 10 := by
        simpa only [Nat.add_assoc] using row_ng (T U L) L (i + 3) hT hi hcT
      simp only [tlNext, Nat.add_zero] at he
      exact he
    have eqNext : Q U L (i + 3) = (R U L (i + 3) + 1) % 10 +
        (R U L (i + 3) + carry (R U L) (L - (i + 4))) % 10 := by
      have he : Q U L (i + 3) = (R U L (i + 3) + carry (R U L) (i + 3)) % 10 +
          (R U L (i + 3) + carry (R U L) (L - (i + 4))) % 10 := by
        simpa only [Nat.add_assoc] using row_ng (R U L) L (i + 3) hR hi hcR
      rw [rlNext] at he
      exact he
    exact opposite_middle_highs_not_eighteen _ _ _ _ (hT.2.2.1 (i + 3) hi) tbNext rbNext
      thNextEq rhNextEq erNext (eqNext.symm.trans forced)


theorem same_u26_nine_one_nine_eighteen_excludes_nine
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    (
    (
    (
    (
    (
    (
    (
    (
    (
    P 25 = 11 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧
    Matched A V 29 3 ∧ U 30 = 12 ∧ P 30 = 2 ∧ A 30 = 9 ∧
    carry A (V - 29) = 1 ∧ carry A (V - 30) = 0 ∧ carry A (V - 31) = 0 ∧
    carry A 31 = 1 ∧ T U L 30 = 4 ∧ carry U (L - 31) = 0 ∧
    carry U 30 = 0 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    SixteenExitRows (R U L 30) (Q U L 30)
      (carry (T U L) (L - 31)) (carry (R U L) (L - 31))) ∧
    ((R U L 30 = 8 ∧ Q U L 30 = 18 ∧
       carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 1) ∨
     (R U L 30 = 9 ∧ Q U L 30 = 9 ∧
       carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 0))) ∧
    (3 ≤ U 31 ∧ U 31 ≤ 9 ∧ carry P 31 = 0 ∧
     (Q U L 30 = 18 → U 31 = 3 ∨ U 31 = 4 ∨ U 31 = 9) ∧
     (Q U L 30 = 9 → U 31 = 4 ∨ U 31 = 5 ∨ U 31 = 6 ∨ U 31 = 9) ∧
     ((V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10) ∨
      (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
        Matched A V 31 (A 31))) ∧
     (Q U L 30 = 9 → 33 ≤ V ∧ 35 ≤ L))) ∧
    (Q U L 30 = 9 → Q U L 31 = 9 →
      carry (Q U L) 31 = 1 ∧
      nextColumns (Q U L) L 31 = (9 + carry (Q U L) (L - 31)) % 10 ∧
      carry (nextColumns (Q U L) L) 31 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 31 = 1 ∧
      Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧
      (Q U L 32 = 9 →
        carry (Q U L) 32 = 1 ∧
        carry (Q U L) (L - 32) = carry (Q U L) (L - 31) ∧
        nextColumns (Q U L) L 32 = (9 + carry (Q U L) (L - 31)) % 10 ∧
        carry (nextColumns (Q U L) L) 32 = 0 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 =
          1 - carry (Q U L) (L - 31)))) ∧
    (Q U L 30 = 18 → EighteenNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) ∧
    (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
      Matched A V 31 (A 31))) ∧
    (Q U L 30 = 9 → NineNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) ∧
    (Q U L 30 = 9 →
      1 ≤ A 31 ∧ A 31 ≤ 6 ∧ A 31 ≤ P 32 ∧ P 32 ≤ A 31 + 10 ∧
      A 31 ≤ U 32 ∧ U 32 ≤ A 31 + 9 ∧
      (Matched A V 32 (P 32 - A 31) ∨
       (A 32 = 9 ∧ P 32 = A 31 + 10 ∧ U 32 = 2 * A 31 + 2 ∧
        carry A (V - 32) = 1 ∧ carry A (V - 33) = 1 ∧ carry A 33 = 0)) ∧
      ((carry U (L - 32) = 1 ∨ U 31 = 9) →
        Matched A V 32 (P 32 - A 31) ∧ 34 ≤ V ∧ 36 ≤ L))) ∧
    (Q U L 30 = 9 → U 31 = 9 →
      A 31 = 6 ∧ P 31 = 16 ∧ 34 ≤ V ∧ 36 ≤ L ∧ carry (Q U L) 32 = 1 ∧
      NineReturnRows (U 32) (T U L 32) (R U L 32) (Q U L 32)
        (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) ∧
      (U 32 = 6 → P 32 = 9 ∧ Matched A V 32 3 ∧ carry P (W - 32) = 0) ∧
      (U 32 = 9 → P 32 = 11 ∧ Matched A V 32 5 ∧ carry P (W - 32) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → Q U L 33 ≠ 9) := by
  have current := same_u26_nine_one_nine_repeated_nine_rows
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen
  obtain ⟨_a31,_p31,_v34,l36,_ql32,row32,_six,_nine⟩ := current.2 q30nine u31nine
  have selected32 : NineReturnRows (U 32) (T U L 32) (R U L 32) 18
      (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) := by
    simpa only [q32eighteen] using row32
  obtain ⟨_u32,t32,r32,_uh33,th33,rh33⟩ := selected_eighteen_row _ _ _ _ _ _ selected32
  have row31 := current.1.1.2 q30nine
  have selected31 : NineNextRows 9 (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)) := by
    simpa only [u31nine] using row31
  obtain ⟨t31,r31,q31,_uh32,_th32,_rh32⟩ := current_nine_port _ _ _ _ _ _ selected31
  obtain ⟨ql31,b31,bl31,_cl31,_q3,_q8,_q12,_q17,_next⟩ :=
    current.1.1.1.1.1.2 q30nine q31
  obtain ⟨_p25,_v31,_l33,_p28,_p29,_q29,_match29,_u30,_p30,_a30,
    _ah29,_ah30,_ah31,_al31,t30,_uh31,_ul30,tl30,rl30,_oldRows⟩ :=
    current.1.1.1.1.1.1.1.1
  have r30 : R U L 30 = 9 := by
    rcases current.1.1.1.1.1.1.1.2 with eighteen | nine
    · exact False.elim ((by decide : (18 : Nat) ≠ 9) (eighteen.2.1.symm.trans q30nine))
    · exact nine.1
  clear current row31 selected31 row32 selected32 _six _nine
  have tl31 : carry (T U L) 31 = 0 := by rw [row_low (T U L) 30,t30,tl30]
  have rl31 : carry (R U L) 31 = 1 := by rw [row_low (R U L) 30,r30,rl30]
  have tl32 : carry (T U L) 32 = 0 := by rw [row_low (T U L) 31,t31,tl31]
  have rl32 : carry (R U L) 32 = 1 := by rw [row_low (R U L) 31,r31,rl31]
  have qb33 := row_bit (Q U L) L (L - 33) hQ (Nat.sub_le _ _)
  have qh32 : carry (Q U L) (L - 32) = 1 := by
    have he : carry (Q U L) (L - 32) = (Q U L 32 + carry (Q U L) (L - 33)) / 10 :=
      row_high (Q U L) L 32 hQ (by omega)
    rw [q32eighteen] at he
    exact he.trans (eighteen_small_div _ qb33)
  have qh31 : carry (Q U L) (L - 31) = 1 := by
    have he : carry (Q U L) (L - 31) = (Q U L 31 + carry (Q U L) (L - 32)) / 10 :=
      row_high (Q U L) L 31 hQ (by omega)
    rw [q31,qh32] at he
    exact he
  have b31zero : nextColumns (Q U L) L 31 = 0 := by
    simpa only [qh31] using b31
  exact fourteen_eight_eighteen_excludes_next_nine U L 31 hT hR hQ hB (by omega)
    hcT hcR hcQ hcB hcC hsmall q31 t32 r32 q32eighteen tl32 rl32 th33 rh33
    ql31 b31zero bl31


#print axioms fourteen_eight_eighteen_excludes_next_nine
#print axioms same_u26_nine_one_nine_eighteen_excludes_nine
end P196.Research.NormalSixteenEighteenNineExclusion
