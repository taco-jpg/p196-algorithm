import P196.Actual196NongrowthAdjacency.TenFourSixteenNineReturnFrontier
import P196.Actual196NongrowthAdjacency.TenThirteenSevenFourthSeventeenLowerBound

/-!
SOURCE_ONLY_UNCOMPILED.
Preserve the complete SAME actual four-predecessor frontier from the first import.
Apply the second import only to its SAME oldest canonical witness.
The additional a<=c removes exactly the [10,13,7,8] exit.
The five remaining prefixes are not claimed to be a closed return family.
Both imported source packets await their current native verification.
-/

namespace P196.Actual196NongrowthAdjacency.TenFourSixteenNineFiveExitSelection

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_ten_four_sixteen_nine_five_exit_selection
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 10) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 16) (h3 : columnSum d W 3 = 9) :
    8 ≤ W ∧ ∃ p q r : Nat → Nat,
      Canonical (orbit 196 (k-1)) p W ∧
      Canonical (orbit 196 (k-2)) q W ∧
      Canonical (orbit 196 (k-3)) r W ∧
      Admissible W (columnSum p W) ∧
      Admissible W (columnSum q W) ∧
      Admissible W (columnSum r W) ∧
      (0 < k ∧ 0 < k-1 ∧ 0 < k-2 ∧ 0 < k-3 ∧
         k-1 < k ∧ k-2 < k-1 ∧ k-3 < k-2 ∧ k-4 < k-3) ∧
      nextWidth (columnSum p W) W = W ∧
      nextWidth (columnSum q W) W = W ∧
      nextWidth (columnSum r W) W = W ∧
      (∀ i : Nat, i < W →
         nextColumns (columnSum p W) W i = columnSum d W i) ∧
      (∀ i : Nat, i < W →
         nextColumns (columnSum q W) W i = columnSum p W i) ∧
      (∀ i : Nat, i < W →
         nextColumns (columnSum r W) W i = columnSum q W i) ∧
      carry (columnSum p W) W = 0 ∧
      carry (columnSum q W) W = 0 ∧
      carry (columnSum r W) W = 0 ∧
      [columnSum p W 0,columnSum p W 1,columnSum p W 2,columnSum p W 3] = [5,2,8,4] ∧
      [carry (columnSum p W) 0,carry (columnSum p W) 1,carry (columnSum p W) 2,
        carry (columnSum p W) 3,carry (columnSum p W) 4] = [0,0,0,0,0] ∧
      [carry (columnSum p W) W,carry (columnSum p W) (W-1),
        carry (columnSum p W) (W-2),carry (columnSum p W) (W-3),
        carry (columnSum p W) (W-4)] = [0,0,0,0,1] ∧
      [columnSum q W 0,columnSum q W 1,columnSum q W 2,columnSum q W 3] = [2,11,3,12] ∧
      [carry (columnSum q W) 0,carry (columnSum q W) 1,carry (columnSum q W) 2,
        carry (columnSum q W) 3,carry (columnSum q W) 4] = [0,0,1,0,1] ∧
      [carry (columnSum q W) W,carry (columnSum q W) (W-1),
        carry (columnSum q W) (W-2),carry (columnSum q W) (W-3),
        carry (columnSum q W) (W-4)] = [0,1,0,1,0] ∧
      [columnSum r W 0,columnSum r W 1,columnSum r W 2,columnSum r W 3] = [1,5,11,15] ∧
      [carry (columnSum r W) 0,carry (columnSum r W) 1,carry (columnSum r W) 2,
        carry (columnSum r W) 3,carry (columnSum r W) 4] = [0,0,0,1,1] ∧
      [carry (columnSum r W) W,carry (columnSum r W) (W-1),
        carry (columnSum r W) (W-2),carry (columnSum r W) (W-3),
        carry (columnSum r W) (W-4)] = [0,0,1,1,1] ∧
      ∃ s : Nat → Nat, ∃ L a b c t : Nat,
        Canonical (orbit 196 (k-4)) s L ∧ Admissible L (columnSum s L) ∧
        7 ≤ L ∧ L+1 = W ∧ L = W-1 ∧ nextWidth (columnSum s L) L = W ∧
        (∀ i : Nat, i < W →
          nextColumns (columnSum s L) L i = columnSum r W i) ∧
        a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1 ∧ carry (columnSum s L) L = 1 ∧
        [columnSum s L 0,columnSum s L 1,columnSum s L 2,columnSum s L 3] =
          [10,4+9*a,7+9*b,8+9*c] ∧
        [carry (columnSum s L) 0,carry (columnSum s L) 1,carry (columnSum s L) 2,
         carry (columnSum s L) 3,carry (columnSum s L) 4] = [0,1,a,b,c] ∧
        [carry (columnSum s L) L,carry (columnSum s L) (L-1),
         carry (columnSum s L) (L-2),carry (columnSum s L) (L-3),
         carry (columnSum s L) (L-4)] = [1,a,b,c,t] ∧
        (L = 7 → c = 0 ∧ t = b) ∧ (L = 8 → c = t) ∧ a+b ≤ 1 ∧ a ≤ c := by
  obtain ⟨hW8,p,q,r,hcanP,hcanQ,hcanR,haP,haQ,haR,hclocks,
    hnextP,hnextQ,hnextR,hjoinP,hjoinQ,hjoinR,hngP,hngQ,hngR,
    hpreP,hloP,hhiP,hpreQ,hloQ,hhiQ,hpreR,hloR,hhiR,
    s,L,a,b,c,t,hcanS,haS,hL7,hLW,hLsub,hnextS,hjoinS,
    hab,hbb,hcb,htb,hgS,hpreS,hloS,hhiS,h7,h8,hselected⟩ :=
    TenFourSixteenNineReturnFrontier.actual196_ten_four_sixteen_nine_return_frontier
      k W d hcanon hW h0 h1 h2 h3
  have hac : a ≤ c := by
    by_cases ha0 : a = 0
    · omega
    have ha1 : a = 1 := by omega
    have hb0 : b = 0 := by omega
    have hcols := hpreS
    simp only [List.cons.injEq,and_true] at hcols
    have hs1 := hcols.2.1
    have hs2 := hcols.2.2.1
    have hs3 := hcols.2.2.2
    have hbound :=
      TenThirteenSevenFourthSeventeenLowerBound.actual196_ten_thirteen_seven_fourth_ge_seventeen
        (k-4) L s hcanS (by omega) hcols.1 (by omega) (by omega)
    omega
  exact ⟨hW8,p,q,r,hcanP,hcanQ,hcanR,haP,haQ,haR,hclocks,
    hnextP,hnextQ,hnextR,hjoinP,hjoinQ,hjoinR,hngP,hngQ,hngR,
    hpreP,hloP,hhiP,hpreQ,hloQ,hhiQ,hpreR,hloR,hhiR,
    s,L,a,b,c,t,hcanS,haS,hL7,hLW,hLsub,hnextS,hjoinS,
    hab,hbb,hcb,htb,hgS,hpreS,hloS,hhiS,h7,h8,hselected,hac⟩

end P196.Actual196NongrowthAdjacency.TenFourSixteenNineFiveExitSelection

#print axioms P196.Actual196NongrowthAdjacency.TenFourSixteenNineFiveExitSelection.actual196_ten_four_sixteen_nine_five_exit_selection
