import P196.Actual196NongrowthAdjacency.OneFourSixThreeIncoming
import P196.Actual196NongrowthAdjacency.TenThreeTwelveZeroObstruction

/-!
SOURCE_ONLY_UNCOMPILED. The complete parent retained-incoming conclusion
is preserved with one extra condition b=0 -> c=e on the SAME p,L,b,c,e,f.
Both parent and the new obstruction are native-pending dependencies.
-/

namespace P196.Actual196NongrowthAdjacency.OneFourSixThreeDiagonalSelection

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_one_four_six_three_retained_diagonal_selection
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 9 ≤ W)
    (h0 : columnSum d W 0 = 1) (h1 : columnSum d W 1 = 4)
    (h2 : columnSum d W 2 = 6) (h3 : columnSum d W 3 = 3)
    (hhigh4 : carry (columnSum d W) (W-4) = 1) :
    10 ≤ W ∧ 13 ≤ k ∧ 0 < k ∧ (k-1) < k ∧
      ∃ p : Nat → Nat, ∃ L : Nat,
        Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
        9 ≤ L ∧ L+1 = W ∧ carry (columnSum p L) L = 1 ∧
        nextWidth (columnSum p L) L = W ∧
        (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
        ∃ b c e f : Nat, b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧ e ≤ c ∧ e ≤ f ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] =
            [10,3+9*b,3+9*c,9*e] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3,
           carry (columnSum p L) 4] = [0,1,b,c,e] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
           carry (columnSum p L) (L-4)] = [1,b,c,e,f] ∧
          (L = 8 → f = e) ∧ (b = 0 → c = e)  := by
  obtain ⟨hW10,hk13,hk,hstrict,p,L,hcanP,ha,hL,hplus,hg,hnext,hjoin,
      b,c,e,f,hb,hc,he,hf,hec,hef,hpre,hlow,hhigh,hfit8⟩ :=
    P196.Actual196NongrowthAdjacency.OneFourSixThreeIncoming.actual196_one_four_six_three_retained_incoming
      k W d hcanon hW h0 h1 h2 h3 hhigh4
  have hselect : b = 0 → c = e := by
    intro hb0
    have hp := hpre
    simp only [List.cons.injEq,and_true] at hp
    have hp1 : columnSum p L 1 = 3 := by
      simpa only [hb0,Nat.mul_zero,Nat.add_zero] using hp.2.1
    exact P196.Actual196NongrowthAdjacency.TenThreeTwelveZeroObstruction.actual196_ten_three_affine_bits_equal
      (k-1) L c e p hcanP (by omega) hc he hec hp.1 hp1 hp.2.2.1 hp.2.2.2
  exact ⟨hW10,hk13,hk,hstrict,p,L,hcanP,ha,hL,hplus,hg,hnext,hjoin,
    b,c,e,f,hb,hc,he,hf,hec,hef,hpre,hlow,hhigh,hfit8,hselect⟩

end P196.Actual196NongrowthAdjacency.OneFourSixThreeDiagonalSelection

#print axioms P196.Actual196NongrowthAdjacency.OneFourSixThreeDiagonalSelection.actual196_one_four_six_three_retained_diagonal_selection
