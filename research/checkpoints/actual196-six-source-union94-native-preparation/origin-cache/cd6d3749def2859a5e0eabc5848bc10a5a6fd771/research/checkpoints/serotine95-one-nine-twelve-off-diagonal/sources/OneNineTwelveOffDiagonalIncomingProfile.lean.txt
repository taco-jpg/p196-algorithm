import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.OneNineTwelveIncomingProfile
import P196.Actual196NongrowthAdjacency.TenEightFourObstruction
import P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction

namespace P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_one_nine_twelve_off_diagonal_incoming_profile
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (h0 : columnSum d W 0 = 1)
    (h1 : columnSum d W 1 = 9)
    (h2 : columnSum d W 2 = 12) :
    6 ≤ W ∧ ∃ r : Nat → Nat, ∃ L u v t : Nat,
      u ≤ 1 ∧ v ≤ 1 ∧ t ≤ 1 ∧ u+v = 1 ∧
      Canonical (orbit 196 (k-1)) r L ∧
      Admissible L (columnSum r L) ∧ 5 ≤ L ∧ L+1 = W ∧
      carry (columnSum r L) L = 1 ∧
      nextWidth (columnSum r L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum r L) L i = columnSum d W i) ∧
      [columnSum r L 0,columnSum r L 1,columnSum r L 2] = [10,8+9*u,4+9*v] ∧
      [carry (columnSum r L) 0,carry (columnSum r L) 1,
        carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,1,u,v] ∧
      [carry (columnSum r L) L,carry (columnSum r L) (L-1),
        carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [1,u,v,t] ∧
      (L = 5 → v = 0 ∧ t = u) ∧
      (L = 6 → t = v) := by
  obtain ⟨e,V,he,hlower,hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hWV : W = V :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hcanon).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) e V he)
  have hW3 : 3 ≤ W := by omega
  have hW4 : 4 ≤ W := by
    apply Decidable.byContradiction
    intro hsmall
    have hs := columnSum_symmetric d W 0 (by omega)
    have hi : W-1-0 = 2 := by omega
    rw [hi,h0,h2] at hs
    omega
  have hk : 0 < k := by omega
  obtain ⟨hW6,r,L,u,v,t,hu,hv,ht,hr,har,hL,hLW,hgrow,hwidth,
      hcols,hprefix,hlow,hhigh,hfive,hsix⟩ :=
    OneNineTwelveIncomingProfile.actual196_one_nine_twelve_incoming_profile
      k W d hk hcanon hW4 h0 h1 h2
  have hp0 : columnSum r L 0 = 10 := (List.cons.inj hprefix).1
  have hp1 : columnSum r L 1 = 8+9*u :=
    (List.cons.inj (List.cons.inj hprefix).2).1
  have hp2 : columnSum r L 2 = 4+9*v :=
    (List.cons.inj (List.cons.inj (List.cons.inj hprefix).2).2).1
  have huv : u+v = 1 := by
    have huCases : u = 0 ∨ u = 1 := by omega
    have hvCases : v = 0 ∨ v = 1 := by omega
    rcases huCases with hu0 | hu1
    · rcases hvCases with hv0 | hv1
      · have hp18 : columnSum r L 1 = 8 := by
          simpa only [hu0,Nat.mul_zero,Nat.add_zero] using hp1
        have hp24 : columnSum r L 2 = 4 := by
          simpa only [hv0,Nat.mul_zero,Nat.add_zero] using hp2
        exact False.elim
          (TenEightFourObstruction.actual196_ten_eight_four_impossible
            (k-1) L r hr hp0 hp18 hp24)
      · omega
    · rcases hvCases with hv0 | hv1
      · omega
      · have hp117 : columnSum r L 1 = 17 := by
          simpa only [hu1,Nat.reduceMul,Nat.reduceAdd] using hp1
        have hp213 : columnSum r L 2 = 13 := by
          simpa only [hv1,Nat.reduceMul,Nat.reduceAdd] using hp2
        exact False.elim
          (TenSeventeenThirteenObstruction.actual196_ten_seventeen_thirteen_impossible
            (k-1) L r hr hp0 hp117 hp213)
  exact ⟨hW6,r,L,u,v,t,hu,hv,ht,huv,hr,har,hL,hLW,hgrow,hwidth,
    hcols,hprefix,hlow,hhigh,hfive,hsix⟩

#print axioms P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile.actual196_one_nine_twelve_off_diagonal_incoming_profile

end P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile
