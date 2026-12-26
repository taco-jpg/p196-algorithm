import P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile

namespace P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile
open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Exact imported statements for established dependency artifact interoperability only. Zero new mathematical endpoint credit. -/

example
    (k W v w : Nat) (d : Nat → Nat)
    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hv : v ≤ 1) (hw : w ≤ 1) (hwv : w ≤ v)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 6+9*v)
    (h3 : columnSum d W 3 = 9*w) :
    ∃ a : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) a L ∧
      Admissible L (columnSum a L) ∧ 4 ≤ L ∧
      nextWidth (columnSum a L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum a L) L i = columnSum d W i) ∧
      ((v = 0 ∧ w = 0 ∧ carry (columnSum a L) L = 1 ∧ L+1 = W ∧
        [(columnSum a L) 0, (columnSum a L) 1, (columnSum a L) 2, (columnSum a L) 3] = [9, 14, 10, 9] ∧
        [carry (columnSum a L) 0, carry (columnSum a L) 1, carry (columnSum a L) 2, carry (columnSum a L) 3, carry (columnSum a L) 4] = [0, 0, 1, 1, 1] ∧
        [carry (columnSum a L) L, carry (columnSum a L) (L-1), carry (columnSum a L) (L-2), carry (columnSum a L) (L-3), carry (columnSum a L) (L-4)] = [1, 1, 1, 0, 0]) ∨
      (carry (columnSum a L) L = 0 ∧ L = W ∧ [(columnSum a L) 0, (columnSum a L) 1] = [5, 2] ∧
        ((v = 0 ∧ w = 0 ∧ (columnSum a L) 2 = 3 ∧ (columnSum a L) 3 = 0 ∧
          [carry (columnSum a L) 0, carry (columnSum a L) 1, carry (columnSum a L) 2, carry (columnSum a L) 3, carry (columnSum a L) 4] = [0, 0, 0, 0, 0] ∧
          [carry (columnSum a L) L, carry (columnSum a L) (L-1), carry (columnSum a L) (L-2), carry (columnSum a L) (L-3), carry (columnSum a L) (L-4)] = [0, 0, 0, 0, 0]) ∨
        (v = 1 ∧ w = 0 ∧ (columnSum a L) 2 = 7 ∧ (columnSum a L) 3 = 10 ∧
          [carry (columnSum a L) 0, carry (columnSum a L) 1, carry (columnSum a L) 2, carry (columnSum a L) 3, carry (columnSum a L) 4] = [0, 0, 0, 0, 1] ∧
          [carry (columnSum a L) L, carry (columnSum a L) (L-1), carry (columnSum a L) (L-2), carry (columnSum a L) (L-3), carry (columnSum a L) (L-4)] = [0, 0, 0, 1, 0]) ∨
        (v = 1 ∧ w = 1 ∧ ∃ b : Nat, b ≤ 1 ∧
          (columnSum a L) 2 = 7 ∧ (columnSum a L) 3 = 9 + 5*b ∧
          [carry (columnSum a L) 0, carry (columnSum a L) 1, carry (columnSum a L) 2, carry (columnSum a L) 3, carry (columnSum a L) 4] = [0, 0, 0, 0, b] ∧
          [carry (columnSum a L) L, carry (columnSum a L) (L-1), carry (columnSum a L) (L-2), carry (columnSum a L) (L-3), carry (columnSum a L) (L-4)] = [0, 0, 0, 1, 1])))) := by
  exact @P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile.actual196_ten_four_surviving_parent_incoming_profile k W v w d hk hc hW hv hw hwv h0 h1 h2 h3

#print axioms P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile.actual196_ten_four_surviving_parent_incoming_profile

end P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile
