import P196.Direct196Nongrowth.Earlier000OlderZeroFifthActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization

example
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
        columnSum f K 4 + epsilon = 10 ∧ carry (columnSum f K) 5 = 1 ∧
        carry (columnSum f K) (K - 5) = epsilon ∧
        ((epsilon = 0 ∧ columnSum f K 4 = 10) ∨
          (epsilon = 1 ∧ columnSum f K 4 = 9)))) := by
  exact P196.Direct196Nongrowth.Earlier000OlderZeroFifthActual.actual196_twelve_eighteen_zero_fifth_predecessors
    t L epsilon theta d hL hepsilon htheta hd h0 h1 h2 h3

#print axioms P196.Direct196Nongrowth.Earlier000OlderZeroFifthActual.actual196_twelve_eighteen_zero_fifth_predecessors
