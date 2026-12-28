import NormalSixteenNineFilter

namespace P196.Research.NormalSixteenNextAncestor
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

private theorem nine_rows_reflected_shape
    (u t r q a b c : Nat) (h : NineNextRows u t r q a b c) :
    4 ≤ u ∧ u ≤ 9 ∧ (a = 1 → u ≤ 6) ∧ (u = 9 → a = 0) := by
  unfold NineNextRows at h
  omega

private theorem self_matched_back_zero (a b : Nat) (h : a = a + 9 * b) : b = 0 := by
  omega

private theorem add_ten_small_mod (a b : Nat) (ha : a ≤ 6) (hb : b ≤ 1) :
    (a + 10 + b) % 10 = a + b := by
  omega

private theorem small_base_next_bounds (a p n u : Nat)
    (ha : a ≤ 6) (hp0 : a ≤ p) (hp1 : p ≤ a + 10) (hn : n ≤ 1)
    (hu : u = (p + 1) % 10 + a + (p + n) / 10) :
    a ≤ u ∧ u ≤ a + 9 := by
  have hp : p ≤ 16 := by omega
  by_cases hLow : p ≤ 8
  · have hMod : (p + 1) % 10 = p + 1 := Nat.mod_eq_of_lt (by omega)
    have hDiv : (p + n) / 10 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hMod, hDiv] at hu
    omega
  · by_cases hNine : p = 9
    · subst p
      have hDiv : (9 + n) / 10 = n := by omega
      rw [hDiv] at hu
      omega
    · have hMod : (p + 1) % 10 = p - 9 := by omega
      have hDiv : (p + n) / 10 = 1 := by omega
      rw [hMod, hDiv] at hu
      omega

private theorem upper_wrap_next_output (a p n u : Nat)
    (ha : a ≤ 6) (hn : n ≤ 1) (hp : p = a + 10)
    (hu : u = (p + 1) % 10 + a + (p + n) / 10) :
    u = 2 * a + 2 := by
  subst p
  have hMod : (a + 10 + 1) % 10 = a + 1 := by omega
  have hDiv : (a + 10 + n) / 10 = 1 := by omega
  rw [hMod, hDiv] at hu
  omega

private theorem upper_wrap_reflected_impossible (a u next bit high : Nat)
    (hBase : a + 3 = u) (hNext : next = 2 * a + 2) (hBit : bit ≤ 1)
    (hHigh : high = (next + bit) / 10)
    (hSmall : high = 1 → u ≤ 6) (hNine : u = 9 → high = 0)
    (hGuard : high = 1 ∨ u = 9) : False := by
  rcases hGuard with hOne | hNineU
  · have hu := hSmall hOne
    have hsum : next + bit < 10 := by omega
    rw [Nat.div_eq_of_lt hsum] at hHigh
    omega
  · have hzero := hNine hNineU
    have hDiv : (next + bit) / 10 = 1 := by omega
    rw [hDiv] at hHigh
    omega

private theorem normal_transfer_subtraction (a x p b : Nat)
    (hp : a ≤ p) (he : x + a = p + 9 * b) : x = p - a + 9 * b := by
  omega


theorem same_u26_nine_one_nine_next_ancestor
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
        Matched A V 32 (P 32 - A 31) ∧ 34 ≤ V ∧ 36 ≤ L)) := by
  have current := same_u26_nine_one_nine_nine_next_rows
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro hQ30
  have rows := current.2 hQ30
  obtain ⟨hV33, hL35, ha31u, hp31, match31⟩ := current.1.2
  have pl31 : carry P 31 = 0 := current.1.1.1.1.2.2.2.1
  clear current
  obtain ⟨hU31lo, hU31hi, hSmall, hNineBack⟩ :=
    nine_rows_reflected_shape _ _ _ _ _ _ _ rows
  clear rows
  have baseLo : 1 ≤ A 31 := by omega
  have baseHi : A 31 ≤ 6 := by omega
  have ah31 : carry A (V - 31) = 0 :=
    self_matched_back_zero _ _ match31.1
  have al32 : carry A 32 = 0 := match31.2.trans ah31
  have ab32 := row_bit A V (V - 32) hA (Nat.sub_le _ _)
  have nbit := row_bit P W (W - 33) hP (Nat.sub_le _ _)
  have ph32bit := row_bit P W (W - 32) hP (Nat.sub_le _ _)
  have emitA : P 32 = A 32 % 10 + A 31 + carry A (V - 32) := by
    have he : P 32 = (A 32 + carry A 32) % 10 +
        (A 31 + carry A (V - 32)) % 10 := by
      have normalized : nextColumns A V 32 = (A 32 + carry A 32) % 10 +
          (A 31 + carry A (V - 32)) % 10 := row_grow A V 31 hA (by omega) hGrowA
      rw [hAP 32 (by omega)] at normalized
      exact normalized
    rw [al32, Nat.add_zero, Nat.mod_eq_of_lt (by omega : A 31 + carry A (V - 32) < 10)] at he
    omega
  have remBound := Nat.mod_lt (A 32) (by decide : 0 < 10)
  have pBounds : A 31 ≤ P 32 ∧ P 32 ≤ A 31 + 10 := by omega
  have pl32 : carry P 32 = 1 := by
    have he : carry P 32 = (P 31 + carry P 31) / 10 := row_low P 31
    rw [hp31, pl31, Nat.add_zero] at he
    have scalar : ∀ a : Nat, a ≤ 6 → (a + 10) / 10 = 1 := by
      intro a ha
      omega
    exact he.trans (scalar _ baseHi)
  have ph32 : carry P (W - 32) = (P 32 + carry P (W - 33)) / 10 :=
    row_high P W 32 hP (by omega)
  have emitP : U 32 = (P 32 + 1) % 10 + A 31 +
      (P 32 + carry P (W - 33)) / 10 := by
    have he : U 32 = (P 32 + carry P 32) % 10 +
        (P 31 + carry P (W - 32)) % 10 := by
      have normalized : nextColumns P W 32 = (P 32 + carry P 32) % 10 +
          (P 31 + carry P (W - 32)) % 10 := row_grow P W 31 hP (by omega) hGrowP
      rw [hPU 32 (by omega)] at normalized
      exact normalized
    rw [pl32, hp31, add_ten_small_mod _ _ baseHi ph32bit, ph32] at he
    simpa only [Nat.add_assoc] using he
  have uBounds := small_base_next_bounds (A 31) (P 32) (carry P (W - 33)) (U 32)
    baseHi pBounds.1 pBounds.2 nbit emitP
  have transfer := same_matched_ancestor_transfer A P V 31 (A 31)
    hA (by omega) hGrowA hAP (by omega) match31
  have alternatives : Matched A V 32 (P 32 - A 31) ∨
      (A 32 = 9 ∧ P 32 = A 31 + 10 ∧ U 32 = 2 * A 31 + 2 ∧
       carry A (V - 32) = 1 ∧ carry A (V - 33) = 1 ∧ carry A 33 = 0) := by
    rcases transfer with normal | lower | upper
    · left
      constructor
      · have he : A 32 + A 31 = P 32 + 9 * carry A (V - 32) := normal.1
        exact normal_transfer_subtraction _ _ _ _ pBounds.1 he
      · exact normal.2
    · have impossible := lower.2.1
      omega
    · right
      obtain ⟨ha, _, hb, hc, hl, hp⟩ := upper
      exact ⟨ha, hp, upper_wrap_next_output _ _ _ _ baseHi nbit hp emitP, hb, hc, hl⟩
  have normal_when : carry U (L - 32) = 1 ∨ U 31 = 9 →
      Matched A V 32 (P 32 - A 31) ∧ 34 ≤ V ∧ 36 ≤ L := by
    intro guard
    have normal : Matched A V 32 (P 32 - A 31) := by
      rcases alternatives with normal | upper
      · exact normal
      · have uh32 : carry U (L - 32) = (U 32 + carry U (L - 33)) / 10 :=
          row_high U L 32 hU (by omega)
        have ub33 := row_bit U L (L - 33) hU (Nat.sub_le _ _)
        exact False.elim (upper_wrap_reflected_impossible _ _ _ _ _
          ha31u upper.2.2.1 ub33 uh32 hSmall hNineBack guard)
    have room := matched_terminal_room A V 32 (P 32 - A 31)
      (by omega) (by omega) hGrowA normal
    exact ⟨normal, by omega, by omega⟩
  exact ⟨baseLo, baseHi, pBounds.1, pBounds.2, uBounds.1, uBounds.2,
    alternatives, normal_when⟩


#print axioms same_u26_nine_one_nine_next_ancestor
end P196.Research.NormalSixteenNextAncestor
