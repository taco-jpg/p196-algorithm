import P196.Direct196Nongrowth.Earlier000OneSixFourIncoming
import P196.Direct196Nongrowth.Earlier000TenFourteenNineIncoming

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
Exact two-parent descent from [1,6,4] in the same ordinary orbit196.
The supplied p at t is preserved. Both predecessor canonical numerals,
all active column maps, the two-step map, widths and every physical carry
port are retained. Arbitrary coefficient-function tails are never equated.
This is a conditional orbit obstruction, not a solution of P196.
-/
namespace P196.Direct196Nongrowth.Earlier000OneSixFourActual196

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000OneSixFourIncoming
open P196.Direct196Nongrowth.Earlier000TenFourteenNineIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem parent_width (t K : Nat) (h : t + 11 ≤ 4 * K) :
    3 ≤ K := by omega
private theorem previous_clock (t : Nat) (ht : 2 ≤ t) :
    t - 1 + 1 = t := by omega
private theorem previous_previous_clock (t : Nat) (ht : 2 ≤ t) :
    t - 2 + 1 = t - 1 := by omega
private theorem previous_two_clock (t : Nat) (ht : 2 ≤ t) :
    t - 2 + 2 = t := by omega

theorem actual196_one_six_four_two_predecessors
    (t L : Nat) (p : Nat → Nat)
    (ht : 2 ≤ t)
    (hp : Canonical (orbit 196 t) p L)
    (hL : 3 ≤ L)
    (h0 : columnSum p L 0 = 1)
    (h1 : columnSum p L 1 = 6)
    (h2 : columnSum p L 2 = 4) :
    ∃ d K e J,
      Canonical (orbit 196 (t - 1)) d K ∧
      Canonical (orbit 196 (t - 2)) e J ∧
      3 ≤ K ∧ 3 ≤ J ∧
      let q := columnSum d K
      let s := columnSum e J
      L = K + 1 ∧ K = J ∧
      (∀ i, i < L → nextColumns q K i = columnSum p L i) ∧
      (∀ i, i < K → nextColumns s J i = q i) ∧
      (iterPairs s J 2).1 = L ∧
      (∀ i, i < L → (iterPairs s J 2).2 i = columnSum p L i) ∧
      (carry q K = 1 ∧ nextWidth q K = K + 1 ∧
       q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
       carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
       carry q (K - 1) = 1 ∧ carry q (K - 2) = 0 ∧
       carry q (K - 3) = 0) ∧
      (carry s J = 0 ∧ nextWidth s J = J ∧
       s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
       carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
       carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
       carry s (J - 3) = 1) := by
  obtain ⟨d, K, hd, hLowerK, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 1)
  obtain ⟨e, J, he, hLowerJ, _⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 2)
  have hK : 3 ≤ K := parent_width (t - 1) K hLowerK
  have hJ : 3 ≤ J := parent_width (t - 2) J hLowerJ
  let q := columnSum d K
  let s := columnSum e J
  have hq : Admissible K q :=
    NormalizationBridge.canonical_admissible _ _ _ hd
  have hs : Admissible J s :=
    NormalizationBridge.canonical_admissible _ _ _ he
  obtain ⟨f, hf, hfm⟩ := representation_next
    (orbit 196 (t - 1)) d q K hd (fun _ _ => rfl)
  have hTimeQ : step (orbit 196 (t - 1)) = orbit 196 t := by
    change orbit 196 (t - 1 + 1) = orbit 196 t
    rw [previous_clock t ht]
  rw [hTimeQ] at hf
  have hPrefixQ :
      DecimalPrefixObstruction.Prefix (nextColumns q K) (nextWidth q K)
        1 6 4 :=
    (DecimalPrefixObstruction.represented_prefix_iff
      (orbit 196 t) f p (nextColumns q K) (nextWidth q K) L
      1 6 4 hf hp hfm).mpr ⟨hL, h0, h1, h2⟩
  have hPhysicalQ := one_six_four_predecessor
    q K hq hK hPrefixQ.2.1 hPrefixQ.2.2.1 hPrefixQ.2.2.2
  obtain ⟨hWidthQ, hSameQ⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 t) f p (nextWidth q K) L hf hp
  have hMapQ : ∀ i, i < L → nextColumns q K i = columnSum p L i := by
    intro i hi
    have hiNext : i < nextWidth q K := by simpa only [hWidthQ] using hi
    exact (hfm i hiNext).symm.trans (hSameQ i hiNext)
  have hLK : L = K + 1 := hWidthQ.symm.trans hPhysicalQ.2.1
  obtain ⟨fPrev, hfPrev, hfPrevM⟩ := representation_next
    (orbit 196 (t - 2)) e s J he (fun _ _ => rfl)
  have hTimeS : step (orbit 196 (t - 2)) = orbit 196 (t - 1) := by
    change orbit 196 (t - 2 + 1) = orbit 196 (t - 1)
    rw [previous_previous_clock t ht]
  rw [hTimeS] at hfPrev
  have hPrefixS :
      DecimalPrefixObstruction.Prefix (nextColumns s J) (nextWidth s J)
        10 14 9 :=
    (DecimalPrefixObstruction.represented_prefix_iff
      (orbit 196 (t - 1)) fPrev d (nextColumns s J) (nextWidth s J) K
      10 14 9 hfPrev hd hfPrevM).mpr
        ⟨hK, hPhysicalQ.2.2.1, hPhysicalQ.2.2.2.1,
          hPhysicalQ.2.2.2.2.1⟩
  have hPhysicalS := ten_fourteen_nine_predecessor
    s J hs hJ hPrefixS.2.1 hPrefixS.2.2.1 hPrefixS.2.2.2
  obtain ⟨hWidthS, hSameS⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 (t - 1)) fPrev d (nextWidth s J) K hfPrev hd
  have hMapS : ∀ i, i < K → nextColumns s J i = q i := by
    intro i hi
    have hiNext : i < nextWidth s J := by simpa only [hWidthS] using hi
    exact (hfPrevM i hiNext).symm.trans (hSameS i hiNext)
  have hKJ : K = J := hWidthS.symm.trans hPhysicalS.2.1
  obtain ⟨fTwo, hfTwo, hfTwoM⟩ := iterPairs_representation
    (orbit 196 (t - 2)) e s J 2 he (fun _ _ => rfl)
  have hTimeTwo : orbit (orbit 196 (t - 2)) 2 = orbit 196 t := by
    rw [← LychrelCertificates.orbit_add, previous_two_clock t ht]
  rw [hTimeTwo] at hfTwo
  obtain ⟨hWidthTwo, hSameTwo⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 t) fTwo p (iterPairs s J 2).1 L hfTwo hp
  have hMapTwo :
      ∀ i, i < L → (iterPairs s J 2).2 i = columnSum p L i := by
    intro i hi
    have hiNext : i < (iterPairs s J 2).1 := by
      simpa only [hWidthTwo] using hi
    exact (hfTwoM i hiNext).symm.trans (hSameTwo i hiNext)
  exact ⟨d, K, e, J, hd, he, hK, hJ, hLK, hKJ, hMapQ, hMapS,
    hWidthTwo, hMapTwo, hPhysicalQ, hPhysicalS⟩

#print axioms actual196_one_six_four_two_predecessors

end P196.Direct196Nongrowth.Earlier000OneSixFourActual196
