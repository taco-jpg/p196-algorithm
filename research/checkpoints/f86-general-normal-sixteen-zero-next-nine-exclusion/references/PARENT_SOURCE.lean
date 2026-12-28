import NormalSixteenZeroReturnRecurrence

namespace P196.Research.NormalSixteenZeroSuccessorAncestors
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

open P196.Research.NormalSixteenEighteenNineExclusion

open P196.Research.NormalSixteenEighteenAncestors

open P196.Research.NormalSixteenEighteenFutureSupport

open P196.Research.NormalSixteenEighteenFiveExclusion

open P196.Research.NormalSixteenTwelveMatchedReturn

open P196.Research.NormalSixteenZeroFutureReturn

open P196.Research.NormalSixteenZeroReturnRecurrence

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

private theorem bit_cases (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by omega
private def ZeroNextShape (u0 q0 u : Nat) : Prop :=
  (u0 = 4 ∧ u = 5) ∨ (u0 = 5 ∧ u = 10) ∨
  (u0 = 6 ∧ q0 = 18 ∧ (u = 9 ∨ u = 12))

private theorem zero_return_next_shape
    (u0 t0 r0 q0 uh th rh u t r q a b c : Nat)
    (current : ZeroFutureReturnRows u0 t0 r0 q0 uh th rh)
    (lower : u0 - 3 ≤ u) (upper : u ≤ u0 + 6)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : uh = (u + a) / 10) (hT : th = (t + b) / 10)
    (hR : rh = (r + c) / 10)
    (het : t = (u + (u0 + 1) / 10) % 10 + (u + a) % 10)
    (her : r = (t + t0 / 10) % 10 + (t + b) % 10)
    (heq : q = (r + (r0 + 1) / 10) % 10 + (r + c) % 10)
    (hnine : q0 = 9 → q = 0 ∨ (5 ≤ q ∧ q ≤ 8))
    (heighteen : q0 = 18 → q = 0 ∨ (5 ≤ q ∧ q ≤ 9) ∨ (14 ≤ q ∧ q ≤ 17)) :
    ZeroNextShape u0 q0 u := by
  unfold ZeroFutureReturnRows at current
  rcases current with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · have choices : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by
      clear hT hR het her heq hnine heighteen
      omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rcases bit_cases a ha with rfl | rfl
    all_goals rcases bit_cases b hb with rfl | rfl
    all_goals rcases bit_cases c hc with rfl | rfl
    all_goals subst t; subst r; subst q; simp [ZeroNextShape] at hU hT hR hnine heighteen ⊢
  · have choices : u = 9 ∨ u = 10 ∨ u = 11 := by
      clear hT hR het her heq hnine heighteen
      omega
    rcases choices with rfl | rfl | rfl
    all_goals rcases bit_cases a ha with rfl | rfl
    all_goals rcases bit_cases b hb with rfl | rfl
    all_goals rcases bit_cases c hc with rfl | rfl
    all_goals subst t; subst r; subst q; simp [ZeroNextShape] at hU hT hR hnine heighteen ⊢
  · have choices : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 := by
      clear hT hR het her heq hnine heighteen
      omega
    rcases choices with rfl | rfl | rfl | rfl
    all_goals rcases bit_cases a ha with rfl | rfl
    all_goals rcases bit_cases b hb with rfl | rfl
    all_goals rcases bit_cases c hc with rfl | rfl
    all_goals subst t; subst r; subst q; simp [ZeroNextShape] at hU hT hR hnine heighteen ⊢
  · have choices : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 := by
      clear hT hR het her heq hnine heighteen
      omega
    rcases choices with rfl | rfl | rfl | rfl
    all_goals rcases bit_cases a ha with rfl | rfl
    all_goals rcases bit_cases b hb with rfl | rfl
    all_goals rcases bit_cases c hc with rfl | rfl
    all_goals subst t; subst r; subst q; simp [ZeroNextShape] at hU hT hR hnine heighteen ⊢
  · have choices : u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by
      clear hT hR het her heq hnine heighteen
      omega
    rcases choices with rfl | rfl | rfl | rfl
    all_goals rcases bit_cases a ha with rfl | rfl
    all_goals rcases bit_cases b hb with rfl | rfl
    all_goals rcases bit_cases c hc with rfl | rfl
    all_goals subst t; subst r; subst q; simp [ZeroNextShape] at hU hT hR hnine heighteen ⊢

def AncestorReturnPorts (u0 q0 u p base : Nat) : Prop :=
  (u0 = 4 ∧ u = 5 ∧ p = 3 ∧ p - base = 2) ∨
  (u0 = 5 ∧ u = 10 ∧ p = 7 ∧ p - base = 5) ∨
  (u0 = 6 ∧ q0 = 18 ∧
    ((u = 9 ∧ p = 5 ∧ p - base = 2) ∨
     (u = 12 ∧ p = 8 ∧ p - base = 5)))

private theorem selected_return_incoming (u0 q0 u p n base : Nat)
    (hBase : base + 3 = u0) (hp0 : base ≤ p) (hp1 : p ≤ base + 10)
    (hn : n ≤ 1) (hu : u = (p + 1) % 10 + base + (p + n) / 10)
    (shape : ZeroNextShape u0 q0 u) :
    AncestorReturnPorts u0 q0 u p base ∧ p ≤ 8 ∧
      (p + n) / 10 = 0 ∧ (p + 1) / 10 = 0 := by
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl | rfl⟩
  · have hb : base = 1 := by omega
    subst base
    have choices : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 := by
      clear hu
      omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rcases bit_cases n hn with rfl | rfl
    all_goals simp [AncestorReturnPorts] at hu ⊢
  · have hb : base = 2 := by omega
    subst base
    have choices : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 := by
      clear hu
      omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rcases bit_cases n hn with rfl | rfl
    all_goals simp [AncestorReturnPorts] at hu ⊢
  · have hb : base = 3 := by omega
    subst base
    have choices : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 := by
      clear hu
      omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rcases bit_cases n hn with rfl | rfl
    all_goals simp [AncestorReturnPorts] at hu ⊢
  · have hb : base = 3 := by omega
    subst base
    have choices : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 := by
      clear hu
      omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rcases bit_cases n hn with rfl | rfl
    all_goals simp [AncestorReturnPorts] at hu ⊢

private theorem transfer_small_matched (base a low alpha beta delta p : Nat)
    (hAlpha : alpha = 0) (hLo : base ≤ p) (hSmall : p ≤ 8)
    (transfer : CarryTransfer base a low alpha beta delta p) :
    a = (p - base) + 9 * beta ∧ low = beta := by
  rcases transfer with normal | lower | upper
  · exact ⟨by have balance := normal.1; omega,normal.2⟩
  · have one := lower.2.1
    omega
  · have large := upper.2.2.2.2.2
    omega

theorem same_u26_nine_one_nine_zero_successor_ancestors
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    ((((((((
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
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → Q U L 33 ≠ 9)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      12 ≤ U 33 ∧ U 33 ≤ 14 ∧ U 33 = P 33 + 10 ∧
      carry P 33 = 1 ∧ carry P (W - 33) = 0 ∧
      ((U 33 = 12 ∧ P 33 = 2 ∧ A 33 = 9 ∧
          carry A (V - 32) = 1 ∧ carry A (V - 33) = 0 ∧
          carry A (V - 34) = 0 ∧ carry A 34 = 1) ∨
       (U 33 = 13 ∧ P 33 = 3 ∧ A 33 = 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L) ∨
       (U 33 = 14 ∧ P 33 = 4 ∧ A 33 = 1 + 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      carry (nextColumns (Q U L) L) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (Q U L) L) 33 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 33 = 0 ∧
      (Q U L 33 = 0 ∨ (5 ≤ Q U L 33 ∧ Q U L 33 ≤ 8) ∨
        (14 ≤ Q U L 33 ∧ Q U L 33 ≤ 17)) ∧
      EighteenFutureRows (U 33) (T U L 33) (R U L 33) (Q U L 33)
        (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      Q U L 33 ≠ 5 ∧ 35 ≤ V ∧ 37 ≤ L ∧
      (U 33 = 12 → Q U L 33 = 0 ∧ P 33 = 2 ∧ carry P 34 = 0 ∧
        U 34 = P 34 % 10 + 2 + carry P (W - 34) ∧ U 34 ≤ 12))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (U 34 = 4 ∨ U 34 = 5 ∨ U 34 = 6 ∨ U 34 = 9) ∧
      A 34 + 3 = U 34 ∧ P 34 = A 34 + 10 ∧ Matched A V 34 (A 34) ∧
      36 ≤ V ∧ 38 ≤ L ∧ carry U 34 = 1 ∧ carry (T U L) 34 = 0 ∧
      carry (R U L) 34 = 1 ∧ carry P (W - 34) = 1 ∧ carry A 35 = 0 ∧ carry P 35 = 1)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (Q U L 34 = 9 ∨ Q U L 34 = 18) ∧ carry (Q U L) 34 = 0 ∧
      nextColumns (Q U L) L 34 = 9 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 34 = 9 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (Q U L) L) 34 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 34 = 0 ∧
      ZeroFutureReturnRows (U 34) (T U L 34) (R U L 34) (Q U L 34)
        (carry U (L - 35)) (carry (T U L) (L - 35)) (carry (R U L) (L - 35)) ∧
      (Q U L 34 = 9 → carry (Q U L) (L - 34) = 0 ∧ carry (Q U L) (L - 35) = 0) ∧
      (Q U L 34 = 18 → carry (Q U L) (L - 34) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      ZeroReturnFrame (Q U L) L 34 ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 34 ∧
      (Q U L 34 = 9 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 8)) ∧
      (Q U L 34 = 18 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 9) ∨
        (14 ≤ Q U L 35 ∧ Q U L 35 ≤ 17)) ∧
      (Q U L 35 = 0 → ZeroReturnFrame (Q U L) L 36 ∧
        (Q U L 36 = 9 ∨ Q U L 36 = 18)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      AncestorReturnPorts (U 34) (Q U L 34) (U 35) (P 35) (A 34) ∧
      Matched A V 35 (P 35 - A 34) ∧
      37 ≤ V ∧ 39 ≤ L ∧ carry P 36 = 0 ∧ carry P (W - 35) = 0 ∧
      (Q U L 35 = 0 →
        (Q U L 36 = 9 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 8)) ∧
        (Q U L 36 = 18 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 9) ∨
          (14 ≤ Q U L 37 ∧ Q U L 37 ≤ 17)) ∧
        (Q U L 37 = 0 → ZeroReturnFrame (Q U L) L 38))) := by
  have current := same_u26_nine_one_nine_zero_return_recurrence
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve
  obtain ⟨uChoices,au34,p34,match34,v36,l38,ul34,tl34,rl34,_ph34,al35,pl35⟩ :=
    current.1.1.2 q30nine u31nine q32eighteen u33twelve
  obtain ⟨_qSupport,_ql34,_b34,_c34,_bh35,_ch35,_bl34,_cl34,rows34,_qNine,_qEighteen⟩ :=
    current.1.2 q30nine u31nine q32eighteen u33twelve
  obtain ⟨_frame,_notStandard,nextNine,nextEighteen,returnZero⟩ :=
    current.2 q30nine u31nine q32eighteen u33twelve
  clear current _qSupport _qNine _qEighteen
  have baseHi : A 34 ≤ 6 := by omega
  clear uChoices
  have ah34 : carry A (V - 34) = 0 := self_matched_back_zero _ _ match34.1
  have ab35 := row_bit A V (V - 35) hA (Nat.sub_le _ _)
  have pn36 := row_bit P W (W - 36) hP (Nat.sub_le _ _)
  have ph35bit := row_bit P W (W - 35) hP (Nat.sub_le _ _)
  have emitA : P 35 = A 35 % 10 + A 34 + carry A (V - 35) := by
    have he : nextColumns A V 35 = (A 35 + carry A 35) % 10 +
        (A 34 + carry A (V - 35)) % 10 := row_grow A V 34 hA (by omega) hGrowA
    rw [hAP 35 (by omega),al35,Nat.add_zero,
      Nat.mod_eq_of_lt (by omega : A 34 + carry A (V - 35) < 10)] at he
    simpa only [Nat.add_assoc] using he
  have remBound := Nat.mod_lt (A 35) (by decide : 0 < 10)
  have pBounds : A 34 ≤ P 35 ∧ P 35 ≤ A 34 + 10 := by omega
  have ph35 : carry P (W - 35) = (P 35 + carry P (W - 36)) / 10 :=
    row_high P W 35 hP (by omega)
  have emitP : U 35 = (P 35 + 1) % 10 + A 34 + (P 35 + carry P (W - 36)) / 10 := by
    have he : nextColumns P W 35 = (P 35 + carry P 35) % 10 +
        (P 34 + carry P (W - 35)) % 10 := row_grow P W 34 hP (by omega) hGrowP
    rw [hPU 35 (by omega),pl35,p34,add_ten_small_mod _ _ baseHi ph35bit,ph35] at he
    simpa only [Nat.add_assoc] using he
  have uBounds := small_base_next_bounds _ _ _ _ baseHi pBounds.1 pBounds.2 pn36 emitP
  have ul35 : carry U 35 = (U 34 + 1) / 10 := by rw [row_low U 34,ul34]
  have tl35 : carry (T U L) 35 = T U L 34 / 10 := by
    simpa only [tl34,Nat.add_zero] using row_low (T U L) 34
  have rl35 : carry (R U L) 35 = (R U L 34 + 1) / 10 := by rw [row_low (R U L) 34,rl34]
  have ub36 := row_bit U L (L - 36) hU (Nat.sub_le _ _)
  have tb36 := row_bit (T U L) L (L - 36) hT (Nat.sub_le _ _)
  have rb36 := row_bit (R U L) L (L - 36) hR (Nat.sub_le _ _)
  have highU : carry U (L - 35) = (U 35 + carry U (L - 36)) / 10 := row_high U L 35 hU (by omega)
  have highT : carry (T U L) (L - 35) = (T U L 35 + carry (T U L) (L - 36)) / 10 := row_high (T U L) L 35 hT (by omega)
  have highR : carry (R U L) (L - 35) = (R U L 35 + carry (R U L) (L - 36)) / 10 := row_high (R U L) L 35 hR (by omega)
  have et : T U L 35 = (U 35 + (U 34 + 1) / 10) % 10 + (U 35 + carry U (L - 36)) % 10 := by
    have he : T U L 35 = (U 35 + carry U 35) % 10 + (U 35 + carry U (L - 36)) % 10 := row_ng U L 35 hU (by omega) hcU
    simpa only [ul35] using he
  have er : R U L 35 = (T U L 35 + T U L 34 / 10) % 10 + (T U L 35 + carry (T U L) (L - 36)) % 10 := by
    have he : R U L 35 = (T U L 35 + carry (T U L) 35) % 10 + (T U L 35 + carry (T U L) (L - 36)) % 10 := row_ng (T U L) L 35 hT (by omega) hcT
    simpa only [tl35] using he
  have eq : Q U L 35 = (R U L 35 + (R U L 34 + 1) / 10) % 10 + (R U L 35 + carry (R U L) (L - 36)) % 10 := by
    have he : Q U L 35 = (R U L 35 + carry (R U L) 35) % 10 + (R U L 35 + carry (R U L) (L - 36)) % 10 := row_ng (R U L) L 35 hR (by omega) hcR
    simpa only [rl35] using he
  have lower : U 34 - 3 ≤ U 35 := by omega
  have upper : U 35 ≤ U 34 + 6 := by omega
  have shape := zero_return_next_shape _ _ _ _ _ _ _ _ _ _ _ _ _ _ rows34
    lower upper ub36 tb36 rb36 highU highT highR et er eq nextNine nextEighteen
  obtain ⟨ports,pSmall,phZero,plZero⟩ := selected_return_incoming _ _ _ _ _ _
    au34 pBounds.1 pBounds.2 pn36 emitP shape
  have transfer := same_matched_ancestor_transfer A P V 34 (A 34)
    hA (by omega) hGrowA hAP (by omega) match34
  have match35 : Matched A V 35 (P 35 - A 34) :=
    transfer_small_matched _ _ _ _ _ _ _ ah34 pBounds.1 pSmall transfer
  have room := matched_terminal_room A V 35 (P 35 - A 34) (by omega) (Nat.le_of_eq hA0) hGrowA match35
  have v37 : 37 ≤ V := by omega
  have l39 : 39 ≤ L := by omega
  have pl360 : carry P 36 = 0 := by
    have he : carry P 36 = (P 35 + carry P 35) / 10 := row_low P 35
    rw [pl35] at he
    exact he.trans plZero
  have ph350 : carry P (W - 35) = 0 := ph35.trans phZero
  refine ⟨ports,match35,v37,l39,pl360,ph350,?_⟩
  intro q350
  have frame36 := (returnZero q350).1
  have future := zero_return_frame_next_support (Q U L) L 36 hQ hB (by omega)
    hcQ hcB hcC hsmall frame36
  exact future

#print axioms same_u26_nine_one_nine_zero_successor_ancestors
end P196.Research.NormalSixteenZeroSuccessorAncestors
