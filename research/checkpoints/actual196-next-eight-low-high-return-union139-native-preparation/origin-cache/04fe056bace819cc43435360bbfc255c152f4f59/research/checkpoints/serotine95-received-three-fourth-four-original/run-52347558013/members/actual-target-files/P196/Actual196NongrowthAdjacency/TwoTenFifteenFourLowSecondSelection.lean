import P196.Actual196NongrowthAdjacency.TwoTenFifteenFourReturnFrontier
import P196.Actual196NongrowthAdjacency.TenFourThreeNineObstruction

/-!
SOURCE_ONLY_UNCOMPILED. Preserve the complete fourth-four SAME-history
frontier and add only the low-second selection a=0 -> c=1. The c=0,
a=1 alternative remains; no actual occurrence or global P196 result
is asserted.
-/

namespace P196.Actual196NongrowthAdjacency.TwoTenFifteenFourLowSecondSelection

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem low_second_guard
    (a b c : Nat) (hc : c ≤ 1) (hbc : b ≤ c)
    (hcut : a = 0 → b = 0 → c = 0 → False) :
    a = 0 → c = 1 := by
  intro ha0
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hcCases with hc0 | hc1
  · have hb0 : b = 0 := by omega
    exact False.elim (hcut ha0 hb0 hc0)
  · exact hc1

/-- The entire prior frontier is retained on the SAME p and q. -/
theorem actual196_two_ten_fifteen_four_low_second_selection
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 10)
    (h2 : columnSum d W 2 = 15) (h3 : columnSum d W 3 = 4) :
    10 ≤ k ∧ 8 ≤ W ∧
      ∃ p q : Nat → Nat, ∃ L a b c t : Nat,
        Canonical (orbit 196 (k-1)) p W ∧ Admissible W (columnSum p W) ∧
        k-1 < k ∧ carry (columnSum p W) W = 0 ∧
        nextWidth (columnSum p W) W = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum p W) W i = columnSum d W i) ∧
        [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] =
          [1,5,7,12] ∧
        [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
         carry (columnSum p W) 3,carry (columnSum p W) 4] = [0,0,0,0,1] ∧
        [carry (columnSum p W) W,carry (columnSum p W) (W-1),
         carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),
         carry (columnSum p W) (W-4)] = [0,0,0,1,0] ∧
        Canonical (orbit 196 ((k-1)-1)) q L ∧ Admissible L (columnSum q L) ∧
        (k-1)-1 < k-1 ∧ 7 ≤ L ∧ L+1 = W ∧
        nextWidth (columnSum q L) L = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum q L) L i = columnSum p W i) ∧
        a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1 ∧ carry (columnSum q L) L = 1 ∧
        [columnSum q L 0,columnSum q L 1,columnSum q L 2,columnSum q L 3] =
          [10,4+9*a,3+9*b,9+9*c] ∧
        [carry (columnSum q L) 0,carry (columnSum q L) 1,carry (columnSum q L) 2,
         carry (columnSum q L) 3,carry (columnSum q L) 4] = [0,1,a,b,c] ∧
        [carry (columnSum q L) L,carry (columnSum q L) (L-1),
         carry (columnSum q L) (L-2),carry (columnSum q L) (L-3),
         carry (columnSum q L) (L-4)] = [1,a,b,c,t] ∧
        b ≤ c ∧ t ≤ c ∧ (L = 7 → c = 1 ∧ t = b) ∧ (L = 8 → c = t) ∧ (a = 0 → c = 1) := by
  obtain ⟨hk10,hW8,p,q,L,a,b,c,t,hcanP,haP,hstrictP,hngP,hnextP,hjoinP,
    hpreP,hlowP,hhighP,hcanQ,haQ,hstrictQ,hL7,hplus,hnextQ,hjoinQ,
    hab,hbb,hcb,htb,hgQ,hpreQ,hlowQ,hhighQ,hbc,htc,h7,h8⟩ :=
    TwoTenFifteenFourReturnFrontier.actual196_two_ten_fifteen_four_return_frontier
      k W d hcanon hW h0 h1 h2 h3
  have hcut : a = 0 → b = 0 → c = 0 → False := by
    intro ha0 hb0 hc0
    have hq := hpreQ
    simp only [ha0,hb0,hc0,Nat.mul_zero,Nat.add_zero,List.cons.injEq,and_true] at hq
    exact TenFourThreeNineObstruction.actual196_ten_four_three_nine_impossible
      ((k-1)-1) L q hcanQ (Nat.le_trans (by decide : 5 ≤ 7) hL7)
      hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have hselect := low_second_guard a b c hcb hbc hcut
  exact ⟨hk10,hW8,p,q,L,a,b,c,t,hcanP,haP,hstrictP,hngP,hnextP,hjoinP,
    hpreP,hlowP,hhighP,hcanQ,haQ,hstrictQ,hL7,hplus,hnextQ,hjoinQ,
    hab,hbb,hcb,htb,hgQ,hpreQ,hlowQ,hhighQ,hbc,htc,h7,h8,hselect⟩

end P196.Actual196NongrowthAdjacency.TwoTenFifteenFourLowSecondSelection

#print axioms P196.Actual196NongrowthAdjacency.TwoTenFifteenFourLowSecondSelection.actual196_two_ten_fifteen_four_low_second_selection
