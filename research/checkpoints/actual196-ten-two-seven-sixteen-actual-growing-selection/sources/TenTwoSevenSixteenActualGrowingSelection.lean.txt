import P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenIncomingCover
import P196.Actual196NongrowthAdjacency.NineTwelveFourThirteenIncomingCover

/-!
SOURCE_ONLY_UNCOMPILED. This direct composition preserves every field of the
corrected TenTwo incoming cover. Its growing branch gains actual predecessor
width at least six and, at the correlated u=1/v=1 port, a further SAME-width
nongrowing predecessor [4,16,6]. Both supplied theorem bodies retain separate
source-review/native gates. No actual occurrence or complete obstruction is
asserted. No scalar diagnostic or historical proof is re-executed here.
-/

namespace P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenActualGrowingSelection

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_ten_two_seven_sixteen_actual_growing_selection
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
             carry (columnSum q L) (L-2),carry (columnSum q L) (L-3)] = [0,1,0,0]))) := by
  obtain ⟨hk,p,L,hp,hpa,hL,hpnext,hpjoin,hmode⟩ :=
    TenTwoSevenSixteenIncomingCover.actual196_ten_two_seven_sixteen_incoming_cover
      k W d b hcanon hW hb h0 h1 h2
  refine ⟨hk,p,L,hp,hpa,hL,hpnext,hpjoin,?_⟩
  rcases hmode with hng | hg
  · exact Or.inl hng
  · rcases hg with
      ⟨hpg,hb0,hL5,hk4,hLW,hpred,hlt,hfourth,u,v,hu,hv,hue,hve,
       hpcols,hplow,hphigh,hcase5,hcase6⟩
    obtain ⟨hp0,hptail1⟩ := List.cons.inj hpcols
    obtain ⟨hp1,hptail2⟩ := List.cons.inj hptail1
    obtain ⟨hp2,_hptail3⟩ := List.cons.inj hptail2
    obtain ⟨hkprev,hL6,hprev5,q,M,hq,hqa,_hM5,_hMle,hqnext,hqjoin,hqmode⟩ :=
      NineTwelveFourThirteenIncomingCover.actual196_nine_twelve_four_thirteen_incoming_cover
        (k-1) L p u hp hL5 hu hp0 hp1 hp2
    have hselected : u = 1 → v = 1 → ∃ q : Nat → Nat,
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
         carry (columnSum q L) (L-2),carry (columnSum q L) (L-3)] = [0,1,0,0] := by
      intro hu1 hv1
      rcases hqmode with hqng | hqg
      · rcases hqng with
          ⟨hqng,hML,_hM6,hqcols,hqlow,hqhigh,_hqcase6,_hqfourth⟩
        subst M
        refine ⟨q,hq,hqa,hqng,hqnext,hqjoin,?_,hqlow,?_⟩
        · simpa only [hu1,Nat.mul_one,Nat.reduceAdd] using hqcols
        · simpa only [hu1,Nat.sub_self] using hqhigh
      · rcases hqg with ⟨_hqg,_hML,_hpred,_hlt,hlow | hhigh⟩
        · have hu0 : u = 0 := hlow.1
          have hbad : (0 : Nat) = 1 := hu0.symm.trans hu1
          cases hbad
        · rcases hhigh with
            ⟨_hu1,_hM7,_hL8,_hkm9,_hqc,_hql,_hqh,_hqfourth,
             hcut,_hqcase7,_hqcase8⟩
          have hupper : carry (columnSum p L) (L-3) = 1 := hve.symm.trans hv1
          have hbad : (0 : Nat) = 1 := hcut.symm.trans hupper
          cases hbad
    have hW7 : 7 ≤ W := by
      rw [← hLW]
      exact Nat.succ_le_succ hL6
    have hk6 : 6 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hprev5 hk)
    exact Or.inr
      ⟨hpg,hb0,hL5,hk4,hLW,hpred,hlt,hfourth,u,v,hu,hv,hue,hve,
       hpcols,hplow,hphigh,hcase5,hcase6,hL6,hW7,hk6,hkprev,hselected⟩

end P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenActualGrowingSelection

#print axioms P196.Actual196NongrowthAdjacency.TenTwoSevenSixteenActualGrowingSelection.actual196_ten_two_seven_sixteen_actual_growing_selection
