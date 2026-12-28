import NormalSixteenZeroNextNineExclusion

namespace P196.Research.NormalSixteenEighteenReturnSuccessor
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

open P196.Research.NormalSixteenZeroSuccessorAncestors

open P196.Research.NormalSixteenZeroNextNineExclusion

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

private theorem bit_cases (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by omega
private theorem matched_five_output_bounds (a alpha beta p : Nat)
    (ha : alpha ≤ 1) (hb : beta ≤ 1)
    (hp : p = (a + alpha) % 10 + (5 + 9 * alpha + beta) % 10) :
    4 ≤ p ∧ p ≤ 15 := by
  have rem := Nat.mod_lt (a + alpha) (by decide : 0 < 10)
  rcases bit_cases alpha ha with rfl | rfl <;>
    rcases bit_cases beta hb with rfl | rfl <;>
    simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] at hp <;> omega

private theorem eight_next_bounds (p n u : Nat)
    (hlo : 4 ≤ p) (hhi : p ≤ 15) (hn : n ≤ 1)
    (hu : u = p % 10 + 8 + (p + n) / 10) :
    9 ≤ u ∧ u ≤ 18 ∧ (u ≤ 9 → p = 10 ∧ u = 9 ∧ (p + n) / 10 = 1) := by
  omega

private theorem eighteen_return_low_carries (t r q a b c l m n : Nat)
    (hl : l ≤ 1) (hm : m ≤ 1) (hn : n ≤ 1)
    (h : EighteenReturnNextRows t r q a b c) :
    (12 + l) / 10 = 1 ∧ (t + m) / 10 = 0 ∧ (r + n) / 10 = 1 := by
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> omega

private theorem zero_return_scalar (u t r q a b c : Nat)
    (hu : 9 ≤ u) (hb : b ≤ 1)
    (hU : (u + a) / 10 = 0) (hT : (t + b) / 10 = 1)
    (hR : (r + c) / 10 = 0)
    (et : t = (u + 1) % 10 + (u + a) % 10)
    (er : r = t % 10 + (t + b) % 10)
    (eq : q = (r + 1) % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0 := by
  have first : u = 9 ∧ a = 0 := by
    clear hb hT hR et er eq
    omega
  obtain ⟨rfl,rfl⟩ := first
  have t9 : t = 9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using et
  subst t
  have b1 : b = 1 := by
    clear hu hU hR et er eq
    omega
  subst b
  have r9 : r = 9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using er
  subst r
  have c0 : c = 0 := by
    clear hu hU hT et er eq
    omega
  subst c
  have q9 : q = 9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using eq
  exact ⟨rfl,rfl,rfl,q9,rfl,rfl,rfl⟩

private theorem five_return_lower_bound (u t a b : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hU : (u + a) / 10 = 1) (hT : (t + b) / 10 = 1)
    (et : t = (u + 1) % 10 + (u + a) % 10) : 14 ≤ u := by
  by_cases large : 14 ≤ u
  · exact large
  have choices : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 := by
    clear hT et
    omega
  rcases choices with rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp at hU hT

private theorem ten_transfer_matched (a low alpha beta delta : Nat)
    (h : CarryTransfer 5 a low alpha beta delta 10) :
    a = 5 + 9 * beta ∧ low = beta := by
  rcases h with normal | lower | upper
  · exact ⟨by have balance := normal.1; omega,normal.2⟩
  · have impossible := lower.2.2.2.2.2
    omega
  · have impossible := upper.2.2.2.2.2
    omega

theorem same_u26_nine_one_nine_eighteen_return_successor
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    ((((((((((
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
        (Q U L 37 = 0 → ZeroReturnFrame (Q U L) L 38)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 35 ≠ 9 ∧ U 35 ≠ 9 ∧
      (Q U L 34 = 18 → U 35 = 12 ∧ P 35 = 8 ∧ Matched A V 35 5 ∧
        EighteenReturnNextRows (T U L 35) (R U L 35) (Q U L 35)
          (carry U (L - 36)) (carry (T U L) (L - 36)) (carry (R U L) (L - 36))))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 → Q U L 34 = 18 →
      4 ≤ P 36 ∧ P 36 ≤ 15 ∧ 9 ≤ U 36 ∧ U 36 ≤ 18 ∧
      (Q U L 35 = 0 →
        U 36 = 9 ∧ T U L 36 = 9 ∧ R U L 36 = 9 ∧ Q U L 36 = 9 ∧
        P 36 = 10 ∧ Matched A V 36 5 ∧ 38 ≤ V ∧ 40 ≤ L ∧
        carry P 37 = 1 ∧ carry P (W - 36) = 1 ∧
        carry U 37 = 1 ∧ carry (T U L) 37 = 0 ∧ carry (R U L) 37 = 1 ∧
        carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 1 ∧
        carry (R U L) (L - 37) = 0) ∧
      (Q U L 35 = 5 → 14 ≤ U 36)) := by
  have current := same_u26_nine_one_nine_zero_next_excludes_nine
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve q3418
  obtain ⟨_qNot9,_uNot9,eighteen⟩ := current.2 q30nine u31nine q32eighteen u33twelve
  obtain ⟨u3512,p358,match35,rows35⟩ := eighteen q3418
  obtain ⟨_ports,_match35,v37,l39,pl36,_ph35,_future⟩ :=
    current.1.2 q30nine u31nine q32eighteen u33twelve
  clear current eighteen _ports _match35 _future
  have alphaBit := row_bit A V (V - 35) hA (Nat.sub_le _ _)
  have betaBit := row_bit A V (V - 36) hA (Nat.sub_le _ _)
  have nextPbit := row_bit P W (W - 37) hP (Nat.sub_le _ _)
  have backPbit := row_bit P W (W - 36) hP (Nat.sub_le _ _)
  have emitA : P 36 = (A 36 + carry A (V - 35)) % 10 +
      (5 + 9 * carry A (V - 35) + carry A (V - 36)) % 10 := by
    have he := row_grow A V 35 hA (by omega) hGrowA
    rw [hAP 36 (by omega),match35.1,match35.2] at he
    exact he
  have pBounds := matched_five_output_bounds _ _ _ _ alphaBit betaBit emitA
  have ph36 : carry P (W - 36) = (P 36 + carry P (W - 37)) / 10 :=
    row_high P W 36 hP (by omega)
  have emitU : U 36 = P 36 % 10 + 8 + carry P (W - 36) := by
    have he := row_grow P W 35 hP (by omega) hGrowP
    rw [hPU 36 (by omega),pl36,p358,Nat.add_zero] at he
    have rem : (8 + carry P (W - 36)) % 10 = 8 + carry P (W - 36) :=
      Nat.mod_eq_of_lt (by omega)
    rw [rem] at he
    simpa only [Nat.add_assoc] using he
  have emitUDiv : U 36 = P 36 % 10 + 8 + (P 36 + carry P (W - 37)) / 10 := by
    simpa only [ph36] using emitU
  have uBounds := eight_next_bounds _ _ _ pBounds.1 pBounds.2 nextPbit emitUDiv
  have lowQuotients := eighteen_return_low_carries _ _ _ _ _ _ _ _ _
    (row_bit U L 35 hU (by omega)) (row_bit (T U L) L 35 hT (by omega))
    (row_bit (R U L) L 35 hR (by omega)) rows35
  have ul36 : carry U 36 = 1 := by
    calc
      carry U 36 = (U 35 + carry U 35) / 10 := row_low U 35
      _ = 1 := by simpa only [u3512] using lowQuotients.1
  have tl36 : carry (T U L) 36 = 0 := (row_low (T U L) 35).trans lowQuotients.2.1
  have rl36 : carry (R U L) 36 = 1 := (row_low (R U L) 35).trans lowQuotients.2.2
  have ub37 := row_bit U L (L - 37) hU (Nat.sub_le _ _)
  have tb37 := row_bit (T U L) L (L - 37) hT (Nat.sub_le _ _)
  have et : T U L 36 = (U 36 + 1) % 10 + (U 36 + carry U (L - 37)) % 10 := by
    simpa only [ul36] using row_ng U L 36 hU (by omega) hcU
  have er : R U L 36 = T U L 36 % 10 + (T U L 36 + carry (T U L) (L - 37)) % 10 := by
    simpa only [tl36,Nat.add_zero] using row_ng (T U L) L 36 hT (by omega) hcT
  have eq : Q U L 36 = (R U L 36 + 1) % 10 + (R U L 36 + carry (R U L) (L - 37)) % 10 := by
    simpa only [rl36] using row_ng (R U L) L 36 hR (by omega) hcR
  refine ⟨pBounds.1,pBounds.2,uBounds.1,uBounds.2.1,?_,?_⟩
  · intro q350
    have cuts : carry U (L - 36) = 0 ∧ carry (T U L) (L - 36) = 1 ∧
        carry (R U L) (L - 36) = 0 := by
      rcases rows35 with row0 | row5
      · exact ⟨row0.2.2.2.1,row0.2.2.2.2.1,row0.2.2.2.2.2⟩
      · exact False.elim ((by decide : (5 : Nat) ≠ 0) (row5.2.2.1.symm.trans q350))
    have highU : (U 36 + carry U (L - 37)) / 10 = 0 := by
      simpa only [cuts.1] using (row_high U L 36 hU (by omega)).symm
    have highT : (T U L 36 + carry (T U L) (L - 37)) / 10 = 1 := by
      simpa only [cuts.2.1] using (row_high (T U L) L 36 hT (by omega)).symm
    have highR : (R U L 36 + carry (R U L) (L - 37)) / 10 = 0 := by
      simpa only [cuts.2.2] using (row_high (R U L) L 36 hR (by omega)).symm
    obtain ⟨u369,t369,r369,q369,uh370,th371,rh370⟩ :=
      zero_return_scalar _ _ _ _ _ _ _ uBounds.1 tb37 highU highT highR et er eq
    obtain ⟨p3610,_u369,div1⟩ := uBounds.2.2 (Nat.le_of_eq u369)
    have ph361 : carry P (W - 36) = 1 := ph36.trans div1
    have transfer := same_matched_ancestor_transfer A P V 35 5 hA (by omega) hGrowA hAP (by decide) match35
    have fixed : CarryTransfer 5 (A 36) (carry A 37) (carry A (V - 35))
        (carry A (V - 36)) (carry A (V - 37)) 10 := by
      simpa only [p3610] using transfer
    have matched36 : Matched A V 36 5 := ten_transfer_matched _ _ _ _ _ fixed
    have room := matched_terminal_room A V 36 5 hA (by omega) (Nat.le_of_eq hA0) hGrowA matched36
    have pl371 : carry P 37 = 1 := by rw [row_low P 36,p3610,pl36]
    have ul371 : carry U 37 = 1 := by rw [row_low U 36,u369,ul36]
    have tl370 : carry (T U L) 37 = 0 := by rw [row_low (T U L) 36,t369,tl36]
    have rl371 : carry (R U L) 37 = 1 := by rw [row_low (R U L) 36,r369,rl36]
    exact ⟨u369,t369,r369,q369,p3610,matched36,by omega,by omega,
      pl371,ph361,ul371,tl370,rl371,uh370,th371,rh370⟩
  · intro q355
    have cuts : carry U (L - 36) = 1 ∧ carry (T U L) (L - 36) = 1 := by
      rcases rows35 with row0 | row5
      · exact False.elim ((by decide : (0 : Nat) ≠ 5) (row0.2.2.1.symm.trans q355))
      · exact ⟨row5.2.2.2.1,row5.2.2.2.2.1⟩
    have highU : (U 36 + carry U (L - 37)) / 10 = 1 := by
      simpa only [cuts.1] using (row_high U L 36 hU (by omega)).symm
    have highT : (T U L 36 + carry (T U L) (L - 37)) / 10 = 1 := by
      simpa only [cuts.2] using (row_high (T U L) L 36 hT (by omega)).symm
    exact five_return_lower_bound _ _ _ _ ub37 tb37 highU highT et


#print axioms same_u26_nine_one_nine_eighteen_return_successor
end P196.Research.NormalSixteenEighteenReturnSuccessor
