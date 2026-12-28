import P196.Actual196NongrowthAdjacency.TenFourThreeUpperBoundSelection
import P196.Actual196NongrowthAdjacency.TenThirteenThreeNineObstruction

/-!
SOURCE_ONLY_UNCOMPILED. Preserve the complete SAME-history parent and
force its fourth-column bit c=1. No actual occurrence or global P196
conclusion is asserted. Both newly imported results await native acceptance.
-/

namespace P196.Actual196NongrowthAdjacency.TwoTenFifteenFourFourthSelection

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The full actual return frontier has c=1 on the SAME p, q and carry data. -/
theorem actual196_two_ten_fifteen_four_fourth_selection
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
        b ≤ c ∧ t ≤ c ∧ (L = 7 → c = 1 ∧ t = b) ∧ (L = 8 → c = t) ∧ (a = 0 → c = 1) ∧ (a = 0 → b = 1) ∧ c = 1 := by
  obtain ⟨hk10,hW8,p,q,L,a,b,c,t,hcanP,haP,hstrictP,hngP,hnextP,hjoinP,
    hpreP,hlowP,hhighP,hcanQ,haQ,hstrictQ,hL7,hplus,hnextQ,hjoinQ,
    hab,hbb,hcb,htb,hgQ,hpreQ,hlowQ,hhighQ,hbc,htc,h7,h8,hselectc,hselectb⟩ :=
    TenFourThreeUpperBoundSelection.actual196_two_ten_fifteen_four_low_second_full_selection
      k W d hcanon hW h0 h1 h2 h3
  have hc1 : c = 1 := by
    by_cases hc0 : c = 0
    · have hb0 : b = 0 := by omega
      have haCases : a = 0 ∨ a = 1 := by omega
      have ha1 : a = 1 := by
        rcases haCases with ha0 | ha1
        · have hcontra := hselectc ha0
          omega
        · exact ha1
      have hq := hpreQ
      simp only [ha1,hb0,hc0,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        Nat.reduceAdd,List.cons.injEq,and_true] at hq
      exact False.elim
        (TenThirteenThreeNineObstruction.actual196_ten_thirteen_three_nine_impossible
          ((k-1)-1) L q hcanQ (Nat.le_trans (by decide : 5 ≤ 7) hL7)
          hq.1 hq.2.1 hq.2.2.1 hq.2.2.2)
    · omega
  exact ⟨hk10,hW8,p,q,L,a,b,c,t,hcanP,haP,hstrictP,hngP,hnextP,hjoinP,
    hpreP,hlowP,hhighP,hcanQ,haQ,hstrictQ,hL7,hplus,hnextQ,hjoinQ,
    hab,hbb,hcb,htb,hgQ,hpreQ,hlowQ,hhighQ,hbc,htc,h7,h8,hselectc,hselectb,hc1⟩

end P196.Actual196NongrowthAdjacency.TwoTenFifteenFourFourthSelection

#print axioms P196.Actual196NongrowthAdjacency.TwoTenFifteenFourFourthSelection.actual196_two_ten_fifteen_four_fourth_selection
