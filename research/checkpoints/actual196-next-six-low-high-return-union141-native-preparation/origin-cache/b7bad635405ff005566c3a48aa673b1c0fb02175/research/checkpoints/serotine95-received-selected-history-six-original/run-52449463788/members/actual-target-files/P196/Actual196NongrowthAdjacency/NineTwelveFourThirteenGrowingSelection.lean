import P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenIncomingCover
import P196.Actual196NongrowthAdjacency.TwoEightFourSixteenThirdLowerBounds
import P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenActualGrowingSelection

/-! SOURCE_ONLY_UNCOMPILED. M193 preserves every SAME witness, clock, full join,
carry list and growing bit alternative. Root proposed the composition; V1
authored this consumer. Imported source-review and native gates remain separate.
No native proof, original, scalar diagnostic or historical suite is executed. -/

namespace P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenGrowingSelection
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem small_affine_excludes_eight (u : Nat)
    (hu : u ≤ 1) (hbound : 8 ≤ 1+5*u) : False := by
  omega

private theorem bit_one_of_nonzero (v : Nat)
    (hv : v ≤ 1) (hne : v ≠ 0) : v = 1 := by
  omega

private theorem eight_le_six_false (hbound : (8 : Nat) ≤ 6) : False := by
  omega

theorem actual196_nine_twelve_four_thirteen_growing_incoming
    (k W : Nat) (d : Nat → Nat) (u : Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W) (hu : u ≤ 1)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 12)
    (h2 : columnSum d W 2 = 4+9*u) :
    k-1 < k ∧ 6 ≤ W ∧ 5 ≤ k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧
      Admissible L (columnSum p L) ∧ 5 ≤ L ∧ L ≤ W ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p L) L i = columnSum d W i) ∧
      (carry (columnSum p L) L = 1 ∧ L+1 = W ∧ L = W-1 ∧ L < W ∧
        ((u = 0 ∧ ∃ a b c : Nat,
          a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
          a = carry (columnSum p L) (L-1) ∧
          b = carry (columnSum p L) (L-2) ∧
          c = carry (columnSum p L) (L-3) ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [18,3+9*a,1+9*b] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,1,a,b] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)] = [1,a,b,c] ∧
          1-b ≤ columnSum d W 3 ∧ columnSum d W 3 ≤ 11-b ∧
          (L = 5 → b = 1 ∧ c = a ∧ columnSum d W 3 = 4) ∧
          (L = 6 → c = b ∧ columnSum d W 3 = 2)) ∨
         (u = 1 ∧ 7 ≤ L ∧ 8 ≤ W ∧ 9 ≤ k ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [18,3,9] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,1,0,0] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)] = [1,0,1,1] ∧
          columnSum d W 3 ≤ 9 ∧ carry (columnSum d W) (W-3) = 0 ∧
          (L = 7 → columnSum d W 3 % 2 = 0 ∧ columnSum d W 3 ≤ 8) ∧
          (L = 8 → columnSum d W 3 ≤ 8)))) := by
  obtain ⟨hk,hW6,hk5,p,L,hp,hpa,hL5,hle,hnext,hjoin,hmode⟩ :=
    NineTwelveFourThirteenIncomingCover.actual196_nine_twelve_four_thirteen_incoming_cover
      k W d u hcanon hW hu h0 h1 h2
  refine ⟨hk,hW6,hk5,p,L,hp,hpa,hL5,hle,hnext,hjoin,?_⟩
  rcases hmode with hng | hg
  · rcases hng with
      ⟨_hng,_hLW,_hL6,hcols,_hlow,_hhigh,_hcase6,_hfourth⟩
    obtain ⟨hp0,htail1⟩ := List.cons.inj hcols
    obtain ⟨hp1,htail2⟩ := List.cons.inj htail1
    obtain ⟨hp2,_htail3⟩ := List.cons.inj htail2
    have hbound :=
      TwoEightFourSixteenThirdLowerBounds.actual196_four_sixteen_third_ge_eight
        (k-1) L p hp hL5 hp0 hp1
    rw [hp2] at hbound
    exact False.elim (small_affine_excludes_eight u hu hbound)
  · exact hg

theorem actual196_ten_two_seven_sixteen_growing_carry_selection
    (k W : Nat) (d : Nat → Nat) (b : Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hW : 5 ≤ W) (hb : b ≤ 1)
    (h0 : columnSum d W 0 = 10)
    (h1 : columnSum d W 1 = 2)
    (h2 : columnSum d W 2 = 7+9*b) :
    k-1 < k ∧ ∃ p : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧
      Admissible L (columnSum p L) ∧ 4 ≤ L ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p L) L i = columnSum d W i) ∧
      ((carry (columnSum p L) L = 0 ∧ L = W ∧
        [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [5,1,3+5*b] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
         carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,0,0,0] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)] = [0,0,0,1-b] ∧
        (k-1)-1 < k-1 ∧ ∃ q : Nat → Nat,
          Canonical (orbit 196 ((k-1)-1)) q L ∧
          Admissible L (columnSum q L) ∧
          carry (columnSum q L) L = 0 ∧ nextWidth (columnSum q L) L = L ∧
          (∀ i : Nat, i < L →
            nextColumns (columnSum q L) L i = columnSum p L i) ∧
          [columnSum q L 0,columnSum q L 1,columnSum q L 2] = [2,10,11+2*b] ∧
          [carry (columnSum q L) 0,carry (columnSum q L) 1,
           carry (columnSum q L) 2,carry (columnSum q L) 3] = [0,0,1,1] ∧
          [carry (columnSum q L) L,carry (columnSum q L) (L-1),
           carry (columnSum q L) (L-2),carry (columnSum q L) (L-3)] = [0,1,1,b]) ∨
       (carry (columnSum p L) L = 1 ∧ b = 0 ∧ 5 ≤ L ∧ 4 ≤ k ∧
        L+1 = W ∧ L = W-1 ∧ L < W ∧ 3 ≤ columnSum d W 3 ∧
        ∃ u v : Nat,
          u ≤ 1 ∧ v ≤ 1 ∧
          u = carry (columnSum p L) (L-2) ∧ v = carry (columnSum p L) (L-3) ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [9,12,4+9*u] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,0,1,u] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)] = [1,1,u,v] ∧
          (L = 5 → u = 0 ∧ v = 1 ∧ columnSum d W 3 = 7) ∧
          (L = 6 → v = u ∧ columnSum d W 3 = 8) ∧
          6 ≤ L ∧ 7 ≤ W ∧ 6 ≤ k ∧ (k-1)-1 < k-1 ∧
          (u = 1 → v = 1 → ∃ q : Nat → Nat,
            Canonical (orbit 196 ((k-1)-1)) q L ∧
            Admissible L (columnSum q L) ∧
            carry (columnSum q L) L = 0 ∧
            nextWidth (columnSum q L) L = L ∧
            (∀ i : Nat, i < L →
              nextColumns (columnSum q L) L i = columnSum p L i) ∧
            [columnSum q L 0,columnSum q L 1,columnSum q L 2] = [4,16,6] ∧
            [carry (columnSum q L) 0,carry (columnSum q L) 1,
             carry (columnSum q L) 2,carry (columnSum q L) 3] = [0,0,1,0] ∧
            [carry (columnSum q L) L,carry (columnSum q L) (L-1),
             carry (columnSum q L) (L-2),carry (columnSum q L) (L-3)] = [0,1,0,0]) ∧ (u = 1 → v = 0))) := by
  obtain ⟨hk,p,L,hp,hpa,hL,hpnext,hpjoin,hmode⟩ :=
    TenTwoSevenSixteenActualGrowingSelection.actual196_ten_two_seven_sixteen_actual_growing_selection
      k W d b hcanon hW hb h0 h1 h2
  refine ⟨hk,p,L,hp,hpa,hL,hpnext,hpjoin,?_⟩
  rcases hmode with hng | hg
  · exact Or.inl hng
  · rcases hg with
      ⟨hpg,hb0,hL5,hk4,hLW,hpred,hlt,hfourth,u,v,hu,hv,hue,hve,
       hpcols,hplow,hphigh,hcase5,hcase6,hL6,hW7,hk6,hkprev,hselected⟩
    have hcut : u = 1 → v = 0 := by
      intro hu1
      by_cases hv0 : v = 0
      · exact hv0
      · have hv1 : v = 1 := bit_one_of_nonzero v hv hv0
        obtain ⟨q,hq,_hqa,_hqng,_hqnext,_hqjoin,hqcols,_hqlow,_hqhigh⟩ :=
          hselected hu1 hv1
        obtain ⟨hq0,hqtail1⟩ := List.cons.inj hqcols
        obtain ⟨hq1,hqtail2⟩ := List.cons.inj hqtail1
        obtain ⟨hq2,_hqtail3⟩ := List.cons.inj hqtail2
        have hbound :=
          TwoEightFourSixteenThirdLowerBounds.actual196_four_sixteen_third_ge_eight
            ((k-1)-1) L q hq hL5 hq0 hq1
        rw [hq2] at hbound
        exact False.elim (eight_le_six_false hbound)
    exact Or.inr
      ⟨hpg,hb0,hL5,hk4,hLW,hpred,hlt,hfourth,u,v,hu,hv,hue,hve,
       hpcols,hplow,hphigh,hcase5,hcase6,hL6,hW7,hk6,hkprev,hselected,hcut⟩

end P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenGrowingSelection

#print axioms P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenGrowingSelection.actual196_nine_twelve_four_thirteen_growing_incoming
#print axioms P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenGrowingSelection.actual196_ten_two_seven_sixteen_growing_carry_selection
