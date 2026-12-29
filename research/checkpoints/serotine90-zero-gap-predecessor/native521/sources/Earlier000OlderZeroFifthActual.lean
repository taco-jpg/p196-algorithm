import P196.Direct196Nongrowth.Earlier000OlderZeroFifthRaw
import P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenActual

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
The unchanged13-input actual parent is retained completely.
The complete original f/K/p/J witness is repeated before the conditional
fifth ports, including both canonical rows and every one/two-step map.
No new actual premise or independently chosen carry bit is introduced.
-/
namespace P196.Direct196Nongrowth.Earlier000OlderZeroFifthActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000OlderZeroFifthRaw
open P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem active_five (L i : Nat) (hL : 5 ≤ L) (hi : i ≤ 4) :
    i < L := by omega

theorem actual196_twelve_eighteen_zero_fifth_predecessors
    (t L epsilon theta : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hepsilon : epsilon ≤ 1) (htheta : theta ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 12)
    (h1 : columnSum d L 1 = 18)
    (h2 : columnSum d L 2 = 6+9*epsilon)
    (h3 : columnSum d L 3 = 3+9*theta) :
    (2 ≤ t ∧ 7 ≤ L ∧
      ∃ f K p J,
        Canonical (orbit 196 (t-1)) f K ∧
        Admissible K (columnSum f K) ∧ K = L ∧
        nextWidth (columnSum f K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum f K) K i = columnSum d L i) ∧
        (carry (columnSum f K) K = 0 ∧ nextWidth (columnSum f K) K = K ∧
      (columnSum f K) 0 = 6 ∧ (columnSum f K) 1 = 9 ∧ (columnSum f K) 2 = 3+4*epsilon ∧
      (columnSum f K) 3 = 1+5*theta+10*epsilon ∧
      carry (columnSum f K) 1 = 0 ∧ carry (columnSum f K) 2 = 0 ∧ carry (columnSum f K) 3 = 0 ∧
      carry (columnSum f K) 4 = epsilon ∧
      carry (columnSum f K) (K-1) = 0 ∧ carry (columnSum f K) (K-2) = 0 ∧
      carry (columnSum f K) (K-3) = epsilon ∧ carry (columnSum f K) (K-4) = 1-theta) ∧
        Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum f K i) ∧
        carry (columnSum p J) J = 1 ∧ 6 ≤ J ∧
        (iterPairs (columnSum p J) J 2).1 = L ∧
        (∀ i, i < L → (iterPairs (columnSum p J) J 2).2 i = columnSum d L i)) ∧
    (∃ f K p J,
      (Canonical (orbit 196 (t-1)) f K ∧
        Admissible K (columnSum f K) ∧ K = L ∧
        nextWidth (columnSum f K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum f K) K i = columnSum d L i) ∧
        (carry (columnSum f K) K = 0 ∧ nextWidth (columnSum f K) K = K ∧
      (columnSum f K) 0 = 6 ∧ (columnSum f K) 1 = 9 ∧ (columnSum f K) 2 = 3+4*epsilon ∧
      (columnSum f K) 3 = 1+5*theta+10*epsilon ∧
      carry (columnSum f K) 1 = 0 ∧ carry (columnSum f K) 2 = 0 ∧ carry (columnSum f K) 3 = 0 ∧
      carry (columnSum f K) 4 = epsilon ∧
      carry (columnSum f K) (K-1) = 0 ∧ carry (columnSum f K) (K-2) = 0 ∧
      carry (columnSum f K) (K-3) = epsilon ∧ carry (columnSum f K) (K-4) = 1-theta) ∧
        Canonical (orbit 196 (t-2)) p J ∧
        Admissible J (columnSum p J) ∧ J+1 = K ∧ 5 ≤ J ∧
        nextWidth (columnSum p J) J = K ∧
        (∀ i, i < K → nextColumns (columnSum p J) J i = columnSum f K i) ∧
        carry (columnSum p J) J = 1 ∧ 6 ≤ J ∧
        (iterPairs (columnSum p J) J 2).1 = L ∧
        (∀ i, i < L → (iterPairs (columnSum p J) J 2).2 i = columnSum d L i)) ∧
      (theta = 0 → columnSum d L 4 = 0 →
        ZeroFifthIncomingPorts (columnSum f K) K epsilon)) := by
  have hOld := actual196_twelve_eighteen_six_two_predecessors
    t L epsilon theta d hL hepsilon htheta hd h0 h1 h2 h3
  obtain ⟨f, K, p, J, hWitness⟩ := hOld.2.2
  have hKeep := hWitness
  obtain ⟨hf, haF, hKL, hWidthF, hMapF, hRaw,
    hp, haP, hJK, hJ5, hWidthP, hMapP, hCarryP, hJ6, hIterWidth, hWhole⟩ := hWitness
  refine ⟨hOld, f, K, p, J, hKeep, ?_⟩
  intro hTheta hZero
  have hK5 : 5 ≤ K := by
    rw [hKL]
    exact hL
  have hK4 := Nat.le_trans (by decide : 4 ≤ 5) hK5
  have h0' := (hMapF 0 (active_five L 0 hL (by decide))).trans h0
  have h1' := (hMapF 1 (active_five L 1 hL (by decide))).trans h1
  have h2' := (hMapF 2 (active_five L 2 hL (by decide))).trans h2
  have h3' := (hMapF 3 (active_five L 3 hL (by decide))).trans h3
  have hFifth := twelve_eighteen_zero_fifth_inverse
    (columnSum f K) K epsilon theta haF hK4 hepsilon htheta h0' h1' h2' h3'
  exact hFifth.2 hK5 hTheta
    ((hMapF 4 (active_five L 4 hL (by decide))).trans hZero)

#print axioms actual196_twelve_eighteen_zero_fifth_predecessors
end P196.Direct196Nongrowth.Earlier000OlderZeroFifthActual
