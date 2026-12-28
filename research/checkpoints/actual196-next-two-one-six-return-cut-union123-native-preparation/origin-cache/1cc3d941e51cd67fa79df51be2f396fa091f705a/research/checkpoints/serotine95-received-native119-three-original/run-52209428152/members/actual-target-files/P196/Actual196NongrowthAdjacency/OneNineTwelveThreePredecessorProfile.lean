import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile
import P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile
import P196.Actual196NongrowthAdjacency.TenEightThirteenIncomingProfile
import P196.Actual196NongrowthAdjacency.EighteenEighteenFourWidthFiveObstruction

namespace P196.Actual196NongrowthAdjacency.OneNineTwelveThreePredecessorProfile

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem selected_ng_g_width_eight
    (W : Nat) (p q : Nat → Nat) (t : Nat)
    (hW : 6 ≤ W) (_ht : t ≤ 1)
    (haq : Admissible (W-1) (columnSum q (W-1)))
    (hgq : carry (columnSum q (W-1)) (W-1) = 1)
    (hcolsQ : ∀ i : Nat, i < W →
      nextColumns (columnSum q (W-1)) (W-1) i = columnSum p W i)
    (hq2 : columnSum q (W-1) 2 = 9+9*t)
    (hql3 : carry (columnSum q (W-1)) 3 = t)
    (hpl3 : carry (columnSum p W) 3 = 1)
    (hph3 : carry (columnSum p W) (W-3) = 0) : 8 ≤ W := by
  have hnot6 : W ≠ 6 := by
    intro hsix
    have hi : W-3 = 3 := by omega
    rw [hi,hpl3] at hph3
    omega
  have hnot7 : W ≠ 7 := by
    intro hseven
    subst W
    change carry (columnSum p 7) 4 = 0 at hph3
    change columnSum q 6 2 = 9+9*t at hq2
    change carry (columnSum q 6) 3 = t at hql3
    have hsym : columnSum q 6 3 = columnSum q 6 2 := by
      simpa only [Nat.reduceSub] using columnSum_symmetric q 6 3 (by decide)
    have hdelay := folded_delay_update (columnSum q 6) 6 2
      (by decide) haq.2.2.2.1
    change extended (columnSum q 6) 6 3 =
      (columnSum q 6 2 + carry (columnSum q 6) 3)%10 at hdelay
    have he := folded_emission_overflow (columnSum q 6) 6 3 (by decide) hgq
    change nextColumns (columnSum q 6) 6 3 =
      (columnSum q 6 3 + carry (columnSum q 6) 3)%10 +
      extended (columnSum q 6) 6 3 at he
    rw [hdelay,hsym,hq2,hql3] at he
    have hmod : (9+9*t+t)%10 = 9 := by omega
    rw [hmod] at he
    have hp3 : columnSum p 7 3 = 18 :=
      (hcolsQ 3 (by decide)).symm.trans he
    have hpc4 : carry (columnSum p 7) 4 = 1 := by
      change (columnSum p 7 3 + carry (columnSum p 7) 3)/10 = 1
      rw [hp3,hpl3]
    rw [hpc4] at hph3
    omega
  omega

theorem actual196_one_nine_twelve_three_predecessor_profile
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (h0 : columnSum d W 0 = 1)
    (h1 : columnSum d W 1 = 9)
    (h2 : columnSum d W 2 = 12) :
    11 ≤ k ∧ 9 ≤ W ∧ ∃ r : Nat → Nat, ∃ L u v t : Nat,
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
      (L = 6 → t = v) ∧
      ((u = 1 ∧ v = 0 ∧
        6 ≤ L ∧ ∃ p q : Nat → Nat, ∃ z s h : Nat,
        z ≤ 1 ∧ s ≤ 1 ∧ h ≤ 1 ∧ z ≤ s ∧
        Canonical (orbit 196 (k-2)) p L ∧
        Canonical (orbit 196 (k-3)) q (L-1) ∧
        Admissible L (columnSum p L) ∧
        Admissible (L-1) (columnSum q (L-1)) ∧ 5 ≤ L-1 ∧
        carry (columnSum p L) L = 0 ∧
        carry (columnSum q (L-1)) (L-1) = 1 ∧
        nextWidth (columnSum p L) L = L ∧
        (∀ i : Nat, i < L →
          nextColumns (columnSum p L) L i = columnSum r L i) ∧
        nextWidth (columnSum q (L-1)) (L-1) = L ∧
        (∀ i : Nat, i < L →
          nextColumns (columnSum q (L-1)) (L-1) i = columnSum p L i) ∧
        [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [5,8,12] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,
          carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,0,0,1] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),
          carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)] = [0,0,1,0] ∧
        [columnSum q (L-1) 0,columnSum q (L-1) 1,columnSum q (L-1) 2] =
          [14,3+9*z,9+9*s] ∧
        [carry (columnSum q (L-1)) 0,carry (columnSum q (L-1)) 1,
          carry (columnSum q (L-1)) 2,carry (columnSum q (L-1)) 3] = [0,1,z,s] ∧
        [carry (columnSum q (L-1)) (L-1),carry (columnSum q (L-1)) ((L-1)-1),
          carry (columnSum q (L-1)) ((L-1)-2),carry (columnSum q (L-1)) ((L-1)-3)] = [1,z,s,h] ∧
        (s = 0 → h = 0) ∧
        (L-1 = 5 → s = 1 ∧ h = z) ∧
        (L-1 = 6 → h = s)) ∨
       (u = 0 ∧ v = 1 ∧
        7 ≤ L ∧
      ∃ p : Nat → Nat, ∃ M : Nat, ∃ q : Nat → Nat, ∃ N h a b : Nat,
        Canonical (orbit 196 (k-2)) p M ∧
        Admissible M (columnSum p M) ∧ 6 ≤ M ∧
        nextWidth (columnSum p M) M = L ∧
        (∀ i : Nat, i < L → nextColumns (columnSum p M) M i = columnSum r L i) ∧
        carry (columnSum p M) M = 1 ∧ M+1 = L ∧ h ≤ 1 ∧
        [columnSum p M 0,columnSum p M 1,columnSum p M 2] = [9,18,13] ∧
        [carry (columnSum p M) 0,carry (columnSum p M) 1,
          carry (columnSum p M) 2,carry (columnSum p M) 3] = [0,0,1,1] ∧
        [carry (columnSum p M) M,carry (columnSum p M) (M-1),
          carry (columnSum p M) (M-2),carry (columnSum p M) (M-3)] = [1,1,1,h] ∧
        (M = 6 → h = 1) ∧
        Canonical (orbit 196 (k-3)) q N ∧
        Admissible N (columnSum q N) ∧ 5 ≤ N ∧
        nextWidth (columnSum q N) N = M ∧
        (∀ i : Nat, i < M → nextColumns (columnSum q N) N i = columnSum p M i) ∧
        carry (columnSum q N) N = 1 ∧ N+1 = M ∧ a ≤ 1 ∧ b ≤ 1 ∧
        [columnSum q N 0,columnSum q N 1,columnSum q N 2] = [18,18,4+9*a] ∧
        [carry (columnSum q N) 0,carry (columnSum q N) 1,
          carry (columnSum q N) 2,carry (columnSum q N) 3] = [0,1,1,a] ∧
        [carry (columnSum q N) N,carry (columnSum q N) (N-1),
          carry (columnSum q N) (N-2),carry (columnSum q N) (N-3)] = [1,1,a,b] ∧
        (N = 5 → a = 0 ∧ b = 1) ∧ (N = 6 → b = a))) := by
  obtain ⟨_hW6,r,L,u,v,t,hu,hv,ht,huv,hr,har,hL,hLW,hgrow,hwidth,
      hcols,hprefix,hlow,hhigh,hfive,hsix⟩ :=
    OneNineTwelveOffDiagonalIncomingProfile.actual196_one_nine_twelve_off_diagonal_incoming_profile
      k W d hcanon h0 h1 h2
  have hp0 : columnSum r L 0 = 10 := (List.cons.inj hprefix).1
  have hp1 : columnSum r L 1 = 8+9*u :=
    (List.cons.inj (List.cons.inj hprefix).2).1
  have hp2 : columnSum r L 2 = 4+9*v :=
    (List.cons.inj (List.cons.inj (List.cons.inj hprefix).2).2).1
  obtain ⟨e,V,he,_hlower,hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hWV : W = V :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d W hcanon).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) e V he)
  have htime1 : (k-1)-1 = k-2 := by omega
  have htime2 : (k-1)-2 = k-3 := by omega
  have huCases : u = 0 ∨ u = 1 := by omega
  rcases huCases with hu0 | hu1
  · have hv1 : v = 1 := by omega
    have hp18 : columnSum r L 1 = 8 := by
      simpa only [hu0,Nat.mul_zero,Nat.add_zero] using hp1
    have hp213 : columnSum r L 2 = 13 := by
      simpa only [hv1,Nat.reduceMul,Nat.reduceAdd] using hp2
    have hprofile :=
      TenEightThirteenIncomingProfile.actual196_ten_eight_thirteen_two_growing_predecessors
        (k-1) L r hr hp0 hp18 hp213
    have hselected := hprofile
    obtain ⟨hL7,p,M,q,N,h,a,b,hp,hap,hM6,hwidthP,hcolsP,hgp,hML,hh,
      hprefixP,hlowP,hhighP,hMcut,hq,haq,hN5,hwidthQ,hcolsQ,hgq,hNM,
      ha,hb,hprefixQ,hlowQ,hhighQ,hNfive,hNsix⟩ := hselected
    have hq0 : columnSum q N 0 = 18 := (List.cons.inj hprefixQ).1
    have hq1 : columnSum q N 1 = 18 :=
      (List.cons.inj (List.cons.inj hprefixQ).2).1
    have hq2 : columnSum q N 2 = 4+9*a :=
      (List.cons.inj (List.cons.inj (List.cons.inj hprefixQ).2).2).1
    have hN6 : 6 ≤ N := by
      by_cases hN : N = 5
      · have ha0 : a = 0 := (hNfive hN).1
        have hqcanon5 : Canonical (orbit 196 ((k-1)-2)) q 5 := by
          simpa only [hN] using hq
        have hq05 : columnSum q 5 0 = 18 := by simpa only [hN] using hq0
        have hq15 : columnSum q 5 1 = 18 := by simpa only [hN] using hq1
        have hq25 : columnSum q 5 2 = 4 := by
          simpa only [hN,ha0,Nat.mul_zero,Nat.add_zero] using hq2
        exact False.elim
          (EighteenEighteenFourWidthFiveObstruction.actual196_eighteen_eighteen_four_width_five_impossible
            ((k-1)-2) q hqcanon5 hq05 hq15 hq25)
      · omega
    have hW9 : 9 ≤ W := by omega
    have hk11 : 11 ≤ k := by omega
    refine ⟨hk11,hW9,r,L,u,v,t,hu,hv,ht,huv,hr,har,hL,hLW,hgrow,hwidth,
      hcols,hprefix,hlow,hhigh,hfive,hsix,Or.inr ?_⟩
    refine ⟨hu0,hv1,?_⟩
    simpa only [htime1,htime2] using hprofile
  · have hv0 : v = 0 := by omega
    have hp117 : columnSum r L 1 = 17 := by
      simpa only [hu1,Nat.reduceMul,Nat.reduceAdd] using hp1
    have hp24 : columnSum r L 2 = 4 := by
      simpa only [hv0,Nat.mul_zero,Nat.add_zero] using hp2
    have hprofile :=
      TenSeventeenFourIncomingProfile.actual196_ten_seventeen_four_incoming_profile
        (k-1) L r hr hp0 hp117 hp24
    have hselected := hprofile
    obtain ⟨hL6,p,q,z,s,h,hz,hs,hh,hzs,hp,hq,hap,haq,hqWide,
      hngp,hgq,hwidthP,hcolsP,hwidthQ,hcolsQ,hprefixP,hlowP,hhighP,
      hprefixQ,hlowQ,hhighQ,hzero,hqfive,hqsix⟩ := hselected
    have hpl3 : carry (columnSum p L) 3 = 1 :=
      (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hlowP).2).2).2).1
    have hph3 : carry (columnSum p L) (L-3) = 0 :=
      (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hhighP).2).2).2).1
    have hq2 : columnSum q (L-1) 2 = 9+9*s :=
      (List.cons.inj (List.cons.inj (List.cons.inj hprefixQ).2).2).1
    have hql3 : carry (columnSum q (L-1)) 3 = s :=
      (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hlowQ).2).2).2).1
    have hL8 : 8 ≤ L :=
      selected_ng_g_width_eight L p q s hL6 hs haq hgq hcolsQ hq2 hql3 hpl3 hph3
    have hW9 : 9 ≤ W := by omega
    have hk11 : 11 ≤ k := by omega
    refine ⟨hk11,hW9,r,L,u,v,t,hu,hv,ht,huv,hr,har,hL,hLW,hgrow,hwidth,
      hcols,hprefix,hlow,hhigh,hfive,hsix,Or.inl ?_⟩
    refine ⟨hu1,hv0,?_⟩
    simpa only [htime1,htime2] using hprofile

#print axioms P196.Actual196NongrowthAdjacency.OneNineTwelveThreePredecessorProfile.actual196_one_nine_twelve_three_predecessor_profile

end P196.Actual196NongrowthAdjacency.OneNineTwelveThreePredecessorProfile
