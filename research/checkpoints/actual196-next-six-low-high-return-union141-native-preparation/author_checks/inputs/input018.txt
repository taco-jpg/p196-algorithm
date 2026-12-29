import P196.Actual196NongrowthAdjacency.NineFifteenOneTenIncoming
import P196.Actual196NongrowthAdjacency.NineSevenTwelveSmallFourthObstruction

/-!
SOURCE_ONLY_UNCOMPILED. This consumer preserves the complete SAME low-family
frontier and appends u ≤ v inside its existing growing branch. Both direct
suppliers and the new obstruction's Task51 import retain their separate gates.
No occurrence, strict-return closure or global P196 conclusion is asserted.
-/

namespace P196.Actual196NongrowthAdjacency.NineFifteenOneTenGrowingSelection

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_nine_fifteen_one_ten_growing_selection
    (k W : Nat) (d : Nat → Nat) (a b : Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 8 ≤ W)
    (haBit : a ≤ 1) (hbBit : b ≤ 1)
    (h0 : columnSum d W 0 = 9) (h1 : columnSum d W 1 = 15)
    (h2 : columnSum d W 2 = 1+9*a) (h3 : columnSum d W 3 = 8+9*b) :
    k-1 < k ∧ (k-1)-1 < k-1 ∧ ∃ p q : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧
      Admissible L (columnSum p L) ∧ 7 ≤ L ∧ L ≤ W ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum p L) L i = columnSum d W i) ∧
      Canonical (orbit 196 ((k-1)-1)) q L ∧
      Admissible L (columnSum q L) ∧
      carry (columnSum q L) L = 0 ∧ nextWidth (columnSum q L) L = L ∧
      (∀ i : Nat, i < L →
        nextColumns (columnSum q L) L i = columnSum p L i) ∧
      ((carry (columnSum p L) L = 0 ∧ L = W ∧
        [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] =
          [4,17,10+4*a,3+10*a+5*b] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
         carry (columnSum p L) 2,carry (columnSum p L) 3,
         carry (columnSum p L) 4] = [0,0,1,1,a] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
         carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
         carry (columnSum p L) (L-4)] = [0,1,1,a,1-b] ∧
        [columnSum q L 0,columnSum q L 1,columnSum q L 2,columnSum q L 3] =
          [2,8,15+2*a,1+5*a+2*b] ∧
        [carry (columnSum q L) 0,carry (columnSum q L) 1,
         carry (columnSum q L) 2,carry (columnSum q L) 3,
         carry (columnSum q L) 4] = [0,0,0,1,0] ∧
        [carry (columnSum q L) L,carry (columnSum q L) (L-1),
         carry (columnSum q L) (L-2),carry (columnSum q L) (L-3),
         carry (columnSum q L) (L-4)] = [0,0,1,0,b] ∧
        (L = 8 → a = 1 ∧ b = 0)) ∨
       (carry (columnSum p L) L = 1 ∧ L+1 = W ∧ L < W ∧ a = 1 ∧ b = 0 ∧
        ∃ u v w t e : Nat,
          u ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ t ≤ 1 ∧ e ≤ 1 ∧
          u = carry (columnSum p L) (L-1) ∧
          v = carry (columnSum p L) (L-2) ∧
          w = carry (columnSum p L) (L-3) ∧
          t = carry (columnSum p L) (L-4) ∧
          e = carry (columnSum q L) (L-4) ∧ e+2*u*w = u+w ∧
          [columnSum p L 0,columnSum p L 1,columnSum p L 2,columnSum p L 3] =
            [18,6+9*u,4+9*v,4+9*w] ∧
          [carry (columnSum p L) 0,carry (columnSum p L) 1,
           carry (columnSum p L) 2,carry (columnSum p L) 3,
           carry (columnSum p L) 4] = [0,1,u,v,w] ∧
          [carry (columnSum p L) L,carry (columnSum p L) (L-1),
           carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
           carry (columnSum p L) (L-4)] = [1,u,v,w,t] ∧
          [columnSum q L 0,columnSum q L 1,columnSum q L 2,columnSum q L 3] =
            [9,3+4*u,2+10*u+4*v,2+10*v-u+(4+u)*w] ∧
          [carry (columnSum q L) 0,carry (columnSum q L) 1,
           carry (columnSum q L) 2,carry (columnSum q L) 3,
           carry (columnSum q L) 4] = [0,0,0,u,v] ∧
          [carry (columnSum q L) L,carry (columnSum q L) (L-1),
           carry (columnSum q L) (L-2),carry (columnSum q L) (L-3),
           carry (columnSum q L) (L-4)] = [0,0,u,v,e] ∧
          (L = 7 → u = 0 ∧ w = 0 ∧ t = v) ∧
          (L = 8 → t = w ∧ e = v) ∧ u ≤ v)) := by
  obtain ⟨hklt,hk1lt,p,q,L,hp,hpa,hL7,hLle,hpnext,hpjoin,
    hq,hqa,hqng,hqnext,hqjoin,hcases⟩ :=
    NineFifteenOneTenIncoming.actual196_nine_fifteen_one_ten_incoming
      k W d a b hcanon hW haBit hbBit h0 h1 h2 h3
  refine ⟨hklt,hk1lt,p,q,L,hp,hpa,hL7,hLle,hpnext,hpjoin,
    hq,hqa,hqng,hqnext,hqjoin,?_⟩
  rcases hcases with hng | hg
  · exact Or.inl hng
  · rcases hg with
      ⟨hpg,hwidth,hLlt,ha1,hb0,u,v,w,t,e,hu,hv,hw,ht,he,
       hue,hve,hwe,hte,hee,heport,hpcols,hplow,hphigh,hqcols,
       hqlow,hqhigh,hcase7,hcase8⟩
    have huv : u ≤ v := by
      by_cases hu0 : u = 0
      · omega
      · have hu1 : u = 1 := by omega
        by_cases hv0 : v = 0
        · obtain ⟨hq0,hqtail1⟩ := List.cons.inj hqcols
          obtain ⟨hq1,hqtail2⟩ := List.cons.inj hqtail1
          obtain ⟨hq2,hqtail3⟩ := List.cons.inj hqtail2
          obtain ⟨hq3,_hqtail4⟩ := List.cons.inj hqtail3
          have hq1' : columnSum q L 1 = 7 := by
            simpa only [hu1] using hq1
          have hq2' : columnSum q L 2 = 12 := by
            simpa only [hu1,hv0] using hq2
          have hq3' : columnSum q L 3 = 1+5*w := by
            simpa only [hu1,hv0] using hq3
          exact False.elim
            (NineSevenTwelveSmallFourthObstruction.actual196_nine_seven_twelve_small_fourth_impossible
              ((k-1)-1) L q w hq (by omega) hw hq0 hq1' hq2' hq3')
        · omega
    exact Or.inr
      ⟨hpg,hwidth,hLlt,ha1,hb0,u,v,w,t,e,hu,hv,hw,ht,he,
       hue,hve,hwe,hte,hee,heport,hpcols,hplow,hphigh,hqcols,
       hqlow,hqhigh,hcase7,hcase8,huv⟩

end P196.Actual196NongrowthAdjacency.NineFifteenOneTenGrowingSelection

#print axioms P196.Actual196NongrowthAdjacency.NineFifteenOneTenGrowingSelection.actual196_nine_fifteen_one_ten_growing_selection
