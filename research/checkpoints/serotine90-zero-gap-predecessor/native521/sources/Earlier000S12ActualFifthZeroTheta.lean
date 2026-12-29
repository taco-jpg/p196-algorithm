import P196.Direct196Nongrowth.Earlier000S12ActualFifthRemainingPorts
import P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenFifthBound

/-! Source-only SAME actual S12 history refinement. Full12 inputs and the complete prior result remain. -/
namespace P196.Direct196Nongrowth.Earlier000S12ActualFifthZeroTheta
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000S12IncomingFourth
open P196.Direct196Nongrowth.Earlier000FourteenBinaryOlderPorts
open P196.Direct196Nongrowth.Earlier000S12ForcedThreeOlder
open P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction
open P196.Direct196Nongrowth.Earlier000S12ActualFifthNeTen
open P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction
open P196.Direct196Nongrowth.Earlier000S12ActualFifthNeTwelve
open P196.Direct196Nongrowth.Earlier000S12FifthRemainingPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

open P196.Direct196Nongrowth.Earlier000S12ActualFifthRemainingPorts
open P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenFifthBound
open P196.Direct196Nongrowth.Earlier000S12FifthMatchedScalar

def ZeroThetaS12FifthPorts
    (r c e : Nat → Nat) (L K b : Nat) : Prop :=
  (b = 14 ∨ b = 15 ∨ b = 16) →
  (b = 15 ∨ b = 16) ∧ 9 ≤ K ∧
  r 4 = 7 ∧ c 4 = 3 ∧ e 3 = 3 ∧ e 4 = 0 ∧
  carry e (K-3) = 0 ∧ carry e (K-4) = 0 ∧
  carry e 4 = 0 ∧ carry e 5 = 0 ∧
  carry r 5 = 0 ∧ carry c 5 = 0 ∧ carry c (L-5) = 0 ∧
  ((b = 15 ∧ carry r (L-5) = 0) ∨
   (b = 16 ∧ carry r (L-5) = 1))

private theorem small_not_high (v : Nat)
    (hs : v = 0 ∨ v = 9) (hh : 10 ≤ v) : False := by omega
private theorem bit_zero (b : Nat) (hb : b ≤ 1) (hne : b ≠ 1) :
    b = 0 := by omega
private theorem ne_fourteen (b : Nat) (h : b = 15 ∨ b = 16) :
    b ≠ 14 := by omega

private theorem zero_theta_select (c e theta back inner : Nat)
    (ht : theta = 0)
    (h : SmallGrowingFifthPorts c e theta back inner) :
    c = 3 ∧ e = 0 ∧ back = 0 ∧ (e+theta)/10 = 0 := by
  rcases h with hz | hn
  · exact hz
  · have hOne := hn.2.1
    exact False.elim (by omega)

private theorem matched_three_select (b r c x y : Nat)
    (hc : c = 3) (h : MatchedFlatFifthPorts b r c x y) :
    r = 7 ∧ y = 0 ∧ ((b = 15 ∧ x = 0) ∨ (b = 16 ∧ x = 1)) := by
  rcases h with h12 | h14 | h15 | h16
  · have hTwo := h12.2.2.1
    exact False.elim (by omega)
  · have hTwo := h14.2.2.1
    exact False.elim (by omega)
  · exact ⟨h15.2.1,h15.2.2.2.2,Or.inl ⟨h15.1,h15.2.2.2.1⟩⟩
  · exact ⟨h16.2.1,h16.2.2.2.2,Or.inr ⟨h16.1,h16.2.2.2.1⟩⟩

theorem actual196_s12_fifth_zero_theta
    (t H a : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hH : 6 ≤ H) (haBit : a ≤ 1)
    (hd : Canonical (orbit 196 t) d H)
    (h0 : columnSum d H 0 = 14)
    (h1 : columnSum d H 1 = 2 + 9 * a)
    (h2 : columnSum d H 2 = 2)
    (h3 : columnSum d H 3 = 9) :
    ((((((((∃ r R c C,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧ R = H ∧ C = H ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i))) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)))) ∧
    ((((∃ r R c C,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧ R = H ∧ C = H ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i))) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      ((FourteenTwoContract (columnSum r R) R a ∧
        FourthNineInputCases (columnSum r R) R a) ∧
       SevenTwoThirdContract (columnSum c C) C a ∧
       TwoOlderFourthCases (columnSum r R) (columnSum c C) R a))) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      ((FourteenTwoContract (columnSum r R) R a ∧
        FourthNineInputCases (columnSum r R) R a) ∧
       SevenTwoThirdContract (columnSum c C) C a ∧
       TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
      S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K a)) ∧ columnSum d H 4 ≠ 10) ∧ columnSum d H 4 ≠ 12) ∧
  ∃ r R c C e K,
    (Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      ((FourteenTwoContract (columnSum r R) R a ∧
        FourthNineInputCases (columnSum r R) R a) ∧
       SevenTwoThirdContract (columnSum c C) C a ∧
       TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
      S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K a) ∧
    RemainingS12FifthPorts (columnSum r R) (columnSum c C)
      (columnSum e K) R K (columnSum d H 4)) ∧
    columnSum d H 4 ≠ 14 ∧
    (∃ r R c C e K,
      ((Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      ((FourteenTwoContract (columnSum r R) R a ∧
        FourthNineInputCases (columnSum r R) R a) ∧
       SevenTwoThirdContract (columnSum c C) C a ∧
       TwoOlderFourthCases (columnSum r R) (columnSum c C) R a) ∧
      S12ForcedThreeOlderPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K a) ∧
    RemainingS12FifthPorts (columnSum r R) (columnSum c C)
      (columnSum e K) R K (columnSum d H 4)) ∧
      ZeroThetaS12FifthPorts (columnSum r R) (columnSum c C)
        (columnSum e K) R K (columnSum d H 4)) := by
  have hOld := actual196_s12_fifth_remaining_ports
    t H a d ht hH haBit hd h0 h1 h2 h3
  have hRetained := hOld
  obtain ⟨r,R,c,C,e,K,hWitness,hRemaining⟩ := hOld.2
  have hWitnessKeep := hWitness
  rcases hWitness with ⟨_hr,_hc,he,_hRH,_hCH,_hKH,hK5,
    _hWidthR,_hMapR,_hWidthC,_hMapC,_hWidthE,_hMapE,_hRawR,_hRawC,
    _hCarryE,_hIterC,_hWholeC,_hIterE,_hWholeE,_hC2,_hBackC3,_hLowC3,
    hEPorts,_hProfiles,hForced⟩
  obtain ⟨_hA,_hR3,_hLowR4,_hBackR4,_hC3,_hLowC4,_hBackC4,
    _hBackE1,hE1,_hLowE2,hE2,hE3,hLowE4⟩ := hForced
  have haE := canonical_admissible _ _ _ he
  have hEpsilon := carry_bounded (columnSum e K) K haE.2.2.1
    (K-2) (Nat.sub_le K 2)
  have hTheta := carry_bounded (columnSum e K) K haE.2.2.1
    (K-3) (Nat.sub_le K 3)
  have hHeadE : columnSum e K 0 = 12 := hEPorts.2.2.1
  have hEF := actual196_twelve_eighteen_fourth_carry_bound
    (t-3) K (carry (columnSum e K) (K-2)) (carry (columnSum e K) (K-3))
    e hK5 hEpsilon hTheta he hHeadE hE1 hE2 hE3
  have hNew : ZeroThetaS12FifthPorts (columnSum r R) (columnSum c C)
      (columnSum e K) R K (columnSum d H 4) := by
    intro hB
    obtain ⟨hK9,hFlat,hLowR5,hLowC5,hSmall,hLowE5,hE4,_hFourteen⟩ :=
      hRemaining hB
    have hThetaZero : carry (columnSum e K) (K-3) = 0 := by
      apply bit_zero _ hTheta
      intro hOne
      exact small_not_high _ hE4 (hEF.2.2 hOne).2
    have hZero := zero_theta_select
      (columnSum c C 4) (columnSum e K 4) (carry (columnSum e K) (K-3))
      (carry (columnSum e K) (K-4)) (carry (columnSum e K) (K-5))
      hThetaZero hSmall
    have hMatched := matched_three_select
      (columnSum d H 4) (columnSum r R 4) (columnSum c C 4)
      (carry (columnSum r R) (R-5)) (carry (columnSum c C) (R-5))
      hZero.1 hFlat
    have hBCase : columnSum d H 4 = 15 ∨ columnSum d H 4 = 16 :=
      hMatched.2.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hE3Zero : columnSum e K 3 = 3 := by
      simpa only [hThetaZero,Nat.mul_zero,Nat.add_zero] using hE3
    have hLow4Zero : carry (columnSum e K) 4 = 0 := hLowE4.trans hThetaZero
    have hLow5Zero : carry (columnSum e K) 5 = 0 := hLowE5.trans hZero.2.2.2
    exact ⟨hBCase,hK9,hMatched.1,hZero.1,hE3Zero,hZero.2.1,
      hThetaZero,hZero.2.2.1,hLow4Zero,hLow5Zero,hLowR5,hLowC5,
      hMatched.2.1,hMatched.2.2⟩
  have hNeFourteen : columnSum d H 4 ≠ 14 := by
    intro h14
    exact ne_fourteen _ (hNew (Or.inl h14)).1 h14
  exact ⟨hRetained,hNeFourteen,r,R,c,C,e,K,⟨hWitnessKeep,hRemaining⟩,hNew⟩

#print axioms actual196_s12_fifth_zero_theta
end P196.Direct196Nongrowth.Earlier000S12ActualFifthZeroTheta
