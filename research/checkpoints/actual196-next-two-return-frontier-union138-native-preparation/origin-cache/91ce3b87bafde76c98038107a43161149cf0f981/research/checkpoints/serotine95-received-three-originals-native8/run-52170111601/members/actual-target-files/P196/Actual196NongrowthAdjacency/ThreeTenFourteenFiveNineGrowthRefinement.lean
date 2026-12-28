import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.SixteenNineSmallClockCompleteProfile
import P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile
import P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineContinuations

/-!
SOURCE_ONLY_UNCOMPILED.

A fourth-column consequence of the retained SAME actual history removes
only the b7=1 corner of the u=0,e=1 growing alternative. The whole parent
conclusion is retained literally with one added b7=0 conjunct.

The accepted SixteenNineSmall and FiveNineNine interfaces are consumed,
not reproved. The clock-completion and full-parent imports are genuinely
source-reviewed but remain native pending. Every delayed digit uses the
actual reflected L-3 carry at output index three.

The two rejected preliminary shortcuts are not claims of this source:
there is no generic upper-small u<=5 exclusion, and the [7,6,12+5b]
reflected carry is 1-b. The final contradiction uses the SAME retained
[5,9,9] row's reflected carry zero. Root95 identified that final retained
cut; R126 authored the saturation argument and this implementation.

No actual occurrence, closed predecessor class, minimum-clock
contradiction, new scalar census, or native acceptance is asserted.
-/

namespace P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineGrowthRefinement

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem actual_upper_seven_fourth_zero
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 16)
    (h1 : columnSum d W 1 = 9)
    (h2 : columnSum d W 2 = 7) :
    columnSum d W 3 = 0 := by
  obtain ⟨_hk10,hW7,r,s,t,v,z,h,hh,
    _hcanR,haR,hngR,_hwidthR,hjoinR,_hpreR,hlowR,hhighR,
    _hcanS,haS,hngS,_hwidthS,hjoinS,_hpreS,hlowS,hhighS,
    _hcanT,haT,hngT,_hwidthT,hjoinT,_hpreT,hlowT,hhighT,
    _hcanV,haV,hngV,_hwidthV,hjoinV,_hpreV,hlowV,hhighV,
    _hcanZ,haZ,hgrowZ,_hwidthZ,hjoinZ,hpreZ,hlowZ,hhighZ⟩ :=
    SixteenNineSmallClockCompleteProfile.actual196_sixteen_nine_small_clock_complete_profile
      k W 7 d hcanon hW (by decide) h0 h1 h2
  simp only [List.cons.injEq, and_true, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceSub] at hlowR hhighR hlowS hhighS hlowT hhighT hlowV hhighV hpreZ hlowZ hhighZ
  have hindex : W-1-3 = W-4 := by omega
  have hindexZ : (W-1)-1-2 = (W-1)-3 := by omega
  have hdelayZ := folded_delay_update (columnSum z (W-1)) (W-1) 2
    (by omega) haZ.2.2.2.1
  simp only [Nat.reduceAdd, hindexZ, hpreZ.2.2, hhighZ.2.2.2] at hdelayZ
  have hemitZ := folded_emission_overflow (columnSum z (W-1)) (W-1) 3
    (by omega) hgrowZ
  rw [hdelayZ, hlowZ.2.2.2, hjoinZ 3 (by omega)] at hemitZ
  have hmodZ := Nat.mod_lt (columnSum z (W-1) 3) (by decide : 0 < 10)
  have hsmallDelay : (1+h)%10 = 1+h := Nat.mod_eq_of_lt (by omega)
  simp only [Nat.add_zero, hsmallDelay] at hemitZ
  have hv3 : columnSum v W 3 ≤ 11 := by omega
  have hv4bound := carry_bounded (columnSum v W) W haV.2.2.1 (W-4)
    (Nat.sub_le W 4)
  have hvl4bound := carry_bounded (columnSum v W) W haV.2.2.1 4 (by omega)
  obtain ⟨hvl4,hvh3⟩ := folded_carry_transition (columnSum v W) W 3
    (by omega) haV.2.2.2.1
  simp only [Nat.reduceAdd, hindex, hlowV.2.2.2, hhighV.2.2.2] at hvl4 hvh3
  have hvl4one : carry (columnSum v W) 4 = 1 := by omega
  have hemitV := next_column_no_overflow (columnSum v W) W 3
    (by omega) haV.2.2.2.1 hngV
  rw [hjoinV 3 (by omega)] at hemitV
  simp only [Nat.reduceAdd, hindex, hvl4one, hlowV.2.2.2,
    hhighV.2.2.2, Nat.reduceMul] at hemitV
  have ht3 : columnSum t W 3 ≤ 4 := by omega
  have ht4bound := carry_bounded (columnSum t W) W haT.2.2.1 (W-4)
    (Nat.sub_le W 4)
  have hemitT := next_column_no_overflow (columnSum t W) W 3
    (by omega) haT.2.2.2.1 hngT
  rw [hjoinT 3 (by omega)] at hemitT
  simp only [Nat.reduceAdd, hindex, hlowT.2.2.2, hhighT.2.2.2,
    Nat.add_zero] at hemitT
  have hs3upper : columnSum s W 3 ≤ 9 := by omega
  have hs4bound := carry_bounded (columnSum s W) W haS.2.2.1 (W-4)
    (Nat.sub_le W 4)
  obtain ⟨hsl4,hsh3⟩ := folded_carry_transition (columnSum s W) W 3
    (by omega) haS.2.2.2.1
  simp only [Nat.reduceAdd, hindex, hlowS.2.2.2, hhighS.2.2.2,
    Nat.add_zero] at hsl4 hsh3
  have hs3 : columnSum s W 3 = 9 := by omega
  have hsh4one : carry (columnSum s W) (W-4) = 1 := by omega
  have hsl4zero : carry (columnSum s W) 4 = 0 := by omega
  have hemitS := next_column_no_overflow (columnSum s W) W 3
    (by omega) haS.2.2.2.1 hngS
  rw [hjoinS 3 (by omega)] at hemitS
  simp only [Nat.reduceAdd, hindex, hlowS.2.2.2, hhighS.2.2.2,
    hsl4zero, hsh4one, hs3, Nat.add_zero, Nat.zero_add, Nat.reduceMul] at hemitS
  have hr3 : columnSum r W 3 = 9 := by omega
  have hr4bound := carry_bounded (columnSum r W) W haR.2.2.1 (W-4)
    (Nat.sub_le W 4)
  obtain ⟨hrl4,hrh3⟩ := folded_carry_transition (columnSum r W) W 3
    (by omega) haR.2.2.2.1
  simp only [Nat.reduceAdd, hindex, hlowR.2.2.2, hhighR.2.2.2,
    hr3, Nat.reduceDiv] at hrl4 hrh3
  have hrh4one : carry (columnSum r W) (W-4) = 1 := by omega
  have hrl4one : carry (columnSum r W) 4 = 1 := by omega
  have hemitR := next_column_no_overflow (columnSum r W) W 3
    (by omega) haR.2.2.2.1 hngR
  rw [hjoinR 3 (by omega)] at hemitR
  simp only [Nat.reduceAdd, hindex, hlowR.2.2.2, hhighR.2.2.2,
    hrl4one, hrh4one, hr3, Nat.reduceMul] at hemitR
  omega

theorem actual196_fourteen_thirteen_fourteen_next_fourth_lower
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 14)
    (h1 : columnSum d W 1 = 13)
    (h2 : columnSum d W 2 = 14) :
    11 ≤ nextColumns (columnSum d W) W 3 := by
  obtain ⟨e,V,hcanE,_hwidthLow,hwidthHigh⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hwidthE := DecimalQuantitativeMass.decimalLength_of_canonical
    (orbit 196 k) e V hcanE
  have hwidthD := DecimalQuantitativeMass.decimalLength_of_canonical
    (orbit 196 k) d W hcanon
  have hk3 : 3 ≤ k := by omega
  have hsecond : columnSum d W 1 = 4+9*1 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using h1
  have hthird : columnSum d W 2 = 5+9*1 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using h2
  obtain ⟨_haOne,hW6,p,q,j,hj,
    _hcanP,haP,hngP,_hwidthP,hjoinP,_hpreP,hlowP,hhighP,
    hcanQ,haQ,hgrowQ,_hwidthQ,hjoinQ,hpreQ,hlowQ,hhighQ⟩ :=
    FiveNineNineIncomingProfile.actual196_fourteen_four_five_selected_growth
      k W 1 1 d hk3 hcanon hW (by decide) (by decide) h0 hsecond hthird
  simp only [List.cons.injEq, and_true, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceSub] at hlowP hhighP hpreQ hlowQ hhighQ
  have hq3 := actual_upper_seven_fourth_zero (k-2) (W-1) q hcanQ
    (by omega) hpreQ.1 hpreQ.2.1 hpreQ.2.2
  have hindexQ : (W-1)-1-3 = (W-1)-4 := by omega
  have hqHigh4 := carry_bounded (columnSum q (W-1)) (W-1) haQ.2.2.1
    ((W-1)-4) (Nat.sub_le (W-1) 4)
  have hqHigh3 := (folded_carry_transition (columnSum q (W-1)) (W-1) 3
    (by omega) haQ.2.2.2.1).2
  simp only [hindexQ, hq3, Nat.zero_add] at hqHigh3
  have hqHigh3zero : carry (columnSum q (W-1)) ((W-1)-3) = 0 := by omega
  have hindexQ2 : (W-1)-1-2 = (W-1)-3 := by omega
  have hdelayQ := folded_delay_update (columnSum q (W-1)) (W-1) 2
    (by omega) haQ.2.2.2.1
  simp only [Nat.reduceAdd, hindexQ2, hpreQ.2.2, hqHigh3zero,
    Nat.add_zero, Nat.reduceMod] at hdelayQ
  have hemitQ := folded_emission_overflow (columnSum q (W-1)) (W-1) 3
    (by omega) hgrowQ
  rw [hdelayQ, hq3, hlowQ.2.2.2, hjoinQ 3 (by omega)] at hemitQ
  simp only [Nat.zero_add, Nat.reduceMod] at hemitQ
  have hp3 : columnSum p W 3 = 7 := by omega
  have hindexP : W-1-3 = W-4 := by omega
  have hpLow4 := (folded_carry_transition (columnSum p W) W 3
    (by omega) haP.2.2.2.1).1
  simp only [Nat.reduceAdd, hlowP.2.2.2, hp3, Nat.reduceDiv] at hpLow4
  have hpLow4zero : carry (columnSum p W) 4 = 0 := by omega
  have hpHigh4 := carry_bounded (columnSum p W) W haP.2.2.1 (W-4)
    (Nat.sub_le W 4)
  have hemitP := next_column_no_overflow (columnSum p W) W 3
    (by omega) haP.2.2.2.1 hngP
  rw [hjoinP 3 (by omega)] at hemitP
  simp only [Nat.reduceAdd, hindexP, hpLow4zero, hlowP.2.2.2,
    hhighP.2.2.2, hp3, Nat.add_zero, Nat.zero_add, Nat.reduceMul] at hemitP
  have hd3low : 15 ≤ columnSum d W 3 := by omega
  have hd3high : columnSum d W 3 ≤ 16 := by omega
  have haD := NormalizationBridge.canonical_admissible (orbit 196 k) d W hcanon
  have hdHigh1 := carry_bounded (columnSum d W) W haD.2.2.1 (W-1)
    (Nat.sub_le W 1)
  have hdHigh0 := (folded_carry_transition (columnSum d W) W 0
    (by omega) haD.2.2.2.1).2
  simp only [Nat.sub_zero, h0] at hdHigh0
  have hgrowD : carry (columnSum d W) W = 1 := by omega
  have hdHigh4 := carry_bounded (columnSum d W) W haD.2.2.1 (W-4)
    (Nat.sub_le W 4)
  have hdHigh3 := (folded_carry_transition (columnSum d W) W 3
    (by omega) haD.2.2.2.1).2
  simp only [hindexP] at hdHigh3
  have hdHigh3one : carry (columnSum d W) (W-3) = 1 := by omega
  have hdLow3 : carry (columnSum d W) 3 = 1 := by
    simp only [carry, h0, h1, h2, Nat.add_zero, Nat.reduceAdd, Nat.reduceDiv]
  have hindexD2 : W-1-2 = W-3 := by omega
  have hdelayD := folded_delay_update (columnSum d W) W 2
    (by omega) haD.2.2.2.1
  simp only [Nat.reduceAdd, hindexD2, h2, hdHigh3one,
    Nat.reduceMod] at hdelayD
  have hemitD := folded_emission_overflow (columnSum d W) W 3 (by omega) hgrowD
  rw [hdelayD, hdLow3] at hemitD
  omega

private theorem small_next_fourth_selects_bits
    (k W a b : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (h0 : columnSum d W 0 = 14)
    (h1 : columnSum d W 1 = 4+9*a)
    (h2 : columnSum d W 2 = 5+9*b)
    (hnext3 : nextColumns (columnSum d W) W 3 ≤ 9) :
    a = 1 ∧ b = 0 := by
  obtain ⟨e,V,hcanE,_hwidthLow,hwidthHigh⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hwidthE := DecimalQuantitativeMass.decimalLength_of_canonical
    (orbit 196 k) e V hcanE
  have hwidthD := DecimalQuantitativeMass.decimalLength_of_canonical
    (orbit 196 k) d W hcanon
  have hk3 : 3 ≤ k := by omega
  have haOne :=
    (FiveNineNineIncomingProfile.actual196_fourteen_four_five_selected_growth
      k W a b d hk3 hcanon hW ha hb h0 h1 h2).1
  have hbZero : b = 0 := by
    by_cases hb0 : b = 0
    · exact hb0
    · have hbOne : b = 1 := by omega
      have hsecond : columnSum d W 1 = 13 := by
        simpa only [haOne, Nat.reduceMul, Nat.reduceAdd] using h1
      have hthird : columnSum d W 2 = 14 := by
        simpa only [hbOne, Nat.reduceMul, Nat.reduceAdd] using h2
      have hlarge :=
        actual196_fourteen_thirteen_fourteen_next_fourth_lower
          k W d hcanon hW h0 hsecond hthird
      omega
  exact ⟨haOne,hbZero⟩

private theorem zero_reflected_third_fourth_le_nine
    (p : Nat → Nat) (L : Nat)
    (ha : Admissible L p) (hL : 4 ≤ L)
    (hhigh : carry p (L-3) = 0) : p 3 ≤ 9 := by
  have h := (folded_carry_transition p L 3 (by omega) ha.2.2.2.1).2
  rw [hhigh] at h
  omega

theorem actual196_three_ten_fourteen_five_nine_growth_refinement
    
    (k W a : Nat) (d : Nat → Nat)
    (ha : a ≤ 1)
    (hcanon : Canonical (orbit 196 k) d W)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 10)
    (h2 : columnSum d W 2 = 14+2*a) :
    5 ≤ W ∧ 3 ≤ k ∧
    ∃ (r : Nat → Nat) (L u v t : Nat),
      4 ≤ L ∧ L+1 = W ∧
      Canonical (orbit 196 (k-1)) r L ∧
      Admissible L (columnSum r L) ∧
      nextWidth (columnSum r L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum r L) L i = columnSum d W i) ∧
      carry (columnSum r L) L = 1 ∧
      u ≤ 1 ∧ v ≤ 1 ∧ t ≤ 1 ∧
      [columnSum r L 0,columnSum r L 1,columnSum r L 2] =
        [12,7+9*u,7+2*a+9*v] ∧
      [carry (columnSum r L) 0,carry (columnSum r L) 1,
       carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,1,u,v] ∧
      [carry (columnSum r L) L,carry (columnSum r L) (L-1),
       carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [1,u,v,t] ∧
      a+u ≤ v+1 ∧
      (a = 1 → v = 0 → t = 0) ∧
      (L = 4 → a = 0 ∧ u = v ∧ t = 1) ∧
      (L = 5 → v = 1 ∧ t = u) ∧
      (L = 6 → t = v) ∧
      (a = 1 →
        v = u ∧ 7 ≤ W ∧ 7 ≤ k ∧ 10 ≤ k ∧
        ∃ (s : Nat → Nat) (M e : Nat),
          Canonical (orbit 196 (k-2)) s M ∧
          Admissible M (columnSum s M) ∧ 4 ≤ M ∧
          nextWidth (columnSum s M) M = L ∧
          (∀ i : Nat, i < L →
            nextColumns (columnSum s M) M i = columnSum r L i) ∧
          carry (columnSum s M) M = 0 ∧ M = L ∧
          e ≤ 1 ∧ u+e ≤ 1 ∧
          [columnSum s M 0,columnSum s M 1,columnSum s M 2] =
            [6,3+5*u,9+5*e] ∧
          [carry (columnSum s M) 0,carry (columnSum s M) 1,
           carry (columnSum s M) 2,carry (columnSum s M) 3] = [0,0,0,e] ∧
          [carry (columnSum s M) M,carry (columnSum s M) (M-1),
           carry (columnSum s M) (M-2),carry (columnSum s M) (M-3)] =
            [0,0,1-u,1-u] ∧
          ((u = 0 ∧ e = 0) ∨ (u = 0 ∧ e = 1) ∨ (u = 1 ∧ e = 0)) ∧
          (u = 0 → e = 0 →
    6 ≤ M ∧
    ∃ p9 q9 r9 s9 : Nat → Nat, ∃ N9 b9 c9 h9 : Nat,
      5 ≤ N9 ∧ N9+1 = M ∧ b9 ≤ 1 ∧ c9 ≤ 1 ∧ h9 ≤ 1 ∧
      Canonical (orbit 196 (k-3)) p9 M ∧
      Admissible M (columnSum p9 M) ∧
      nextWidth (columnSum p9 M) M = M ∧
      (∀ i : Nat, i < M →
        nextColumns (columnSum p9 M) M i = columnSum s M i) ∧
      carry (columnSum p9 M) M = 0 ∧
      [(columnSum p9 M) 0,(columnSum p9 M) 1,(columnSum p9 M) 2] = [3,1,9+5*b9] ∧
      [carry (columnSum p9 M) 0,carry (columnSum p9 M) 1,
       carry (columnSum p9 M) 2,carry (columnSum p9 M) 3] = [0,0,0,b9] ∧
      [carry (columnSum p9 M) M,carry (columnSum p9 M) (M-1),
       carry (columnSum p9 M) (M-2),carry (columnSum p9 M) (M-3)] = [0,0,1,1] ∧
      Canonical (orbit 196 (k-4)) q9 M ∧
      Admissible M (columnSum q9 M) ∧
      nextWidth (columnSum q9 M) M = M ∧
      (∀ i : Nat, i < M →
        nextColumns (columnSum q9 M) M i = columnSum p9 M i) ∧
      carry (columnSum q9 M) M = 0 ∧
      [(columnSum q9 M) 0,(columnSum q9 M) 1,(columnSum q9 M) 2] = [1,10,14+2*b9] ∧
      [carry (columnSum q9 M) 0,carry (columnSum q9 M) 1,
       carry (columnSum q9 M) 2,carry (columnSum q9 M) 3] = [0,0,1,1] ∧
      [carry (columnSum q9 M) M,carry (columnSum q9 M) (M-1),
       carry (columnSum q9 M) (M-2),carry (columnSum q9 M) (M-3)] = [0,1,1,b9] ∧
      Canonical (orbit 196 (k-5)) r9 N9 ∧
      Admissible N9 (columnSum r9 N9) ∧
      nextWidth (columnSum r9 N9) N9 = M ∧
      (∀ i : Nat, i < M →
        nextColumns (columnSum r9 N9) N9 i = columnSum q9 M i) ∧
      carry (columnSum r9 N9) N9 = 1 ∧
      [(columnSum r9 N9) 0,(columnSum r9 N9) 1,(columnSum r9 N9) 2] = [10,18,5+2*b9+9*c9] ∧
      [carry (columnSum r9 N9) 0,carry (columnSum r9 N9) 1,
       carry (columnSum r9 N9) 2,carry (columnSum r9 N9) 3] = [0,1,1,c9] ∧
      [carry (columnSum r9 N9) N9,carry (columnSum r9 N9) (N9-1),
       carry (columnSum r9 N9) (N9-2),carry (columnSum r9 N9) (N9-3)] = [1,1,c9,h9] ∧
      Canonical (orbit 196 (k-6)) s9 N9 ∧
      Admissible N9 (columnSum s9 N9) ∧
      nextWidth (columnSum s9 N9) N9 = N9 ∧
      (∀ i : Nat, i < N9 →
        nextColumns (columnSum s9 N9) N9 i = columnSum r9 N9 i) ∧
      carry (columnSum s9 N9) N9 = 0 ∧
      [(columnSum s9 N9) 0,(columnSum s9 N9) 1,(columnSum s9 N9) 2] = [5,9,2+b9+5*c9] ∧
      [carry (columnSum s9 N9) 0,carry (columnSum s9 N9) 1,
       carry (columnSum s9 N9) 2,carry (columnSum s9 N9) 3] = [0,0,0,0] ∧
      [carry (columnSum s9 N9) N9,carry (columnSum s9 N9) (N9-1),
       carry (columnSum s9 N9) (N9-2),carry (columnSum s9 N9) (N9-3)] = [0,0,0,1-c9] ∧
      (b9 = 0 → c9 = 0 →
    ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 5 ≤ N7 ∧
      carry (columnSum r7 N7) N7 = 0 ∧ N7 = N9 ∧
      nextWidth (columnSum r7 N7) N7 = N9 ∧
      (∀ i : Nat, i < N9 → nextColumns (columnSum r7 N7) N7 i = columnSum s9 N9 i) ∧
      ∃ a7 : Nat, a7 ≤ 1 ∧
        [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,11-a7] ∧
        [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
         carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,1] ∧
        [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
         carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,a7]) ∧
      (b9 = 1 → c9 = 0 →
    ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 4 ≤ N7 ∧
      nextWidth (columnSum r7 N7) N7 = N9 ∧
      (∀ i : Nat, i < N9 → nextColumns (columnSum r7 N7) N7 i = columnSum s9 N9 i) ∧
      ((carry (columnSum r7 N7) N7 = 0 ∧ N7 = N9 ∧ 5 ≤ N7 ∧
        ∃ a7 : Nat, a7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,11] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,1] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,1-a7]) ∨
       (carry (columnSum r7 N7) N7 = 1 ∧ N7+1 = N9 ∧ 5 ≤ N7 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [14,13,9] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,1,1,1] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [1,1,0,0]))) ∧
      (b9 = 0 → c9 = 1 →
        8 ≤ W ∧
    6 ≤ N9 ∧ ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 4 ≤ N7 ∧
      nextWidth (columnSum r7 N7) N7 = N9 ∧
      (∀ i : Nat, i < N9 → nextColumns (columnSum r7 N7) N7 i = columnSum s9 N9 i) ∧
      ((carry (columnSum r7 N7) N7 = 0 ∧ N7 = N9 ∧ 6 ≤ N7 ∧
        ∃ a7 : Nat, a7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,13] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,1] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,1-a7]) ∨
       (carry (columnSum r7 N7) N7 = 1 ∧ N7+1 = N9 ∧ 5 ≤ N7 ∧
        ∃ a7 b7 h7 : Nat, a7 ≤ 1 ∧ b7 ≤ 1 ∧ h7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [14,4+9*a7,3+9*b7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,1,a7,b7] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [1,a7,b7,h7] ∧
          (N7 = 5 → b7 = 1 ∧ h7 = a7)))) ∧
      (b9 = 1 → c9 = 1 →
    ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 4 ≤ N7 ∧
      nextWidth (columnSum r7 N7) N7 = N9 ∧
      (∀ i : Nat, i < N9 → nextColumns (columnSum r7 N7) N7 i = columnSum s9 N9 i) ∧
      ((carry (columnSum r7 N7) N7 = 0 ∧ N7 = N9 ∧ 5 ≤ N7 ∧
        ∃ a7 : Nat, a7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,14-a7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,1] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,a7] ∧
          (N7 = 5 → a7 = 0)) ∨
       (carry (columnSum r7 N7) N7 = 1 ∧ N7+1 = N9 ∧
        ∃ a7 b7 h7 : Nat, a7 ≤ 1 ∧ b7 ≤ 1 ∧ h7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [14,4+9*a7,4+9*b7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,1,a7,b7] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [1,a7,b7,h7] ∧
          (N7 = 4 → a7 = b7 ∧ h7 = 1) ∧
          (N7 = 5 → b7 = 0 ∧ h7 = a7))))) ∧
          (u = 0 → e = 1 →
            8 ≤ W ∧
    7 ≤ M ∧ ∃ p14 q14 r14 s14 : Nat → Nat, ∃ h14 : Nat, h14 ≤ 1 ∧
        Canonical (orbit 196 (k-3)) p14 M ∧
        Admissible M (columnSum p14 M) ∧
        carry (columnSum p14 M) M = 0 ∧
        nextWidth (columnSum p14 M) M = M ∧
        (∀ i : Nat, i < M →
          nextColumns (columnSum p14 M) M i = columnSum s M i) ∧
        [(columnSum p14 M) 0,(columnSum p14 M) 1,(columnSum p14 M) 2] = [3,1,17] ∧
        [carry (columnSum p14 M) 0,carry (columnSum p14 M) 1,carry (columnSum p14 M) 2,carry (columnSum p14 M) 3] = [0,0,0,1] ∧
        [carry (columnSum p14 M) M,carry (columnSum p14 M) (M-1),carry (columnSum p14 M) (M-2),carry (columnSum p14 M) (M-3)] = [0,0,1,0] ∧
        Canonical (orbit 196 (k-4)) q14 M ∧
        Admissible M (columnSum q14 M) ∧
        carry (columnSum q14 M) M = 0 ∧
        nextWidth (columnSum q14 M) M = M ∧
        (∀ i : Nat, i < M →
          nextColumns (columnSum q14 M) M i = columnSum p14 M i) ∧
        [(columnSum q14 M) 0,(columnSum q14 M) 1,(columnSum q14 M) 2] = [1,10,18] ∧
        [carry (columnSum q14 M) 0,carry (columnSum q14 M) 1,carry (columnSum q14 M) 2,carry (columnSum q14 M) 3] = [0,0,1,1] ∧
        [carry (columnSum q14 M) M,carry (columnSum q14 M) (M-1),carry (columnSum q14 M) (M-2),carry (columnSum q14 M) (M-3)] = [0,1,1,0] ∧
        Canonical (orbit 196 (k-5)) r14 (M-1) ∧
        Admissible (M-1) (columnSum r14 (M-1)) ∧
        carry (columnSum r14 (M-1)) (M-1) = 1 ∧
        nextWidth (columnSum r14 (M-1)) (M-1) = M ∧
        (∀ i : Nat, i < M →
          nextColumns (columnSum r14 (M-1)) (M-1) i = columnSum q14 M i) ∧
        [(columnSum r14 (M-1)) 0,(columnSum r14 (M-1)) 1,(columnSum r14 (M-1)) 2] = [10,18,18] ∧
        [carry (columnSum r14 (M-1)) 0,carry (columnSum r14 (M-1)) 1,carry (columnSum r14 (M-1)) 2,carry (columnSum r14 (M-1)) 3] = [0,1,1,1] ∧
        [carry (columnSum r14 (M-1)) (M-1),carry (columnSum r14 (M-1)) ((M-1)-1),carry (columnSum r14 (M-1)) ((M-1)-2),carry (columnSum r14 (M-1)) ((M-1)-3)] = [1,1,1,h14] ∧
        Canonical (orbit 196 (k-6)) s14 (M-1) ∧
        Admissible (M-1) (columnSum s14 (M-1)) ∧
        carry (columnSum s14 (M-1)) (M-1) = 0 ∧
        nextWidth (columnSum s14 (M-1)) (M-1) = (M-1) ∧
        (∀ i : Nat, i < (M-1) →
          nextColumns (columnSum s14 (M-1)) (M-1) i = columnSum r14 (M-1) i) ∧
        [(columnSum s14 (M-1)) 0,(columnSum s14 (M-1)) 1,(columnSum s14 (M-1)) 2] = [5,9,9] ∧
        [carry (columnSum s14 (M-1)) 0,carry (columnSum s14 (M-1)) 1,carry (columnSum s14 (M-1)) 2,carry (columnSum s14 (M-1)) 3] = [0,0,0,0] ∧
        [carry (columnSum s14 (M-1)) (M-1),carry (columnSum s14 (M-1)) ((M-1)-1),carry (columnSum s14 (M-1)) ((M-1)-2),carry (columnSum s14 (M-1)) ((M-1)-3)] = [0,0,0,0] ∧
    ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 4 ≤ N7 ∧
      nextWidth (columnSum r7 N7) N7 = (M-1) ∧
      (∀ i : Nat, i < (M-1) → nextColumns (columnSum r7 N7) N7 i = columnSum s14 (M-1) i) ∧
      ((carry (columnSum r7 N7) N7 = 0 ∧ N7 = (M-1) ∧
        ∃ a7 b7 : Nat, a7 ≤ 1 ∧ b7 ≤ 1 ∧ a7 ≤ b7 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,9+5*b7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,b7] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,1-a7]) ∨
       (carry (columnSum r7 N7) N7 = 1 ∧ N7+1 = (M-1) ∧ 5 ≤ N7 ∧
        ∃ a7 b7 h7 : Nat, a7 ≤ 1 ∧ b7 ≤ 1 ∧ h7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [14,4+9*a7,5+9*b7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,1,a7,b7] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [1,a7,b7,h7] ∧
          b7 = 0 ∧ 9 ≤ W ∧
    a7 = 1 ∧ 6 ≤ N7 ∧ ∃ p7 q7 : Nat → Nat, ∃ j7 : Nat, j7 ≤ 1 ∧
        Canonical (orbit 196 (k-8)) p7 N7 ∧
        Admissible N7 (columnSum p7 N7) ∧
        carry (columnSum p7 N7) N7 = 0 ∧
        nextWidth (columnSum p7 N7) N7 = N7 ∧
        (∀ i : Nat, i < N7 →
          nextColumns (columnSum p7 N7) N7 i = columnSum r7 N7 i) ∧
        [(columnSum p7 N7) 0,(columnSum p7 N7) 1,(columnSum p7 N7) 2] = [7,6,12+5*b7] ∧
        [carry (columnSum p7 N7) 0,carry (columnSum p7 N7) 1,carry (columnSum p7 N7) 2,carry (columnSum p7 N7) 3] = [0,0,0,1] ∧
        [carry (columnSum p7 N7) N7,carry (columnSum p7 N7) (N7-1),carry (columnSum p7 N7) (N7-2),carry (columnSum p7 N7) (N7-3)] = [0,0,1,1-b7] ∧
        Canonical (orbit 196 (k-9)) q7 (N7-1) ∧
        Admissible (N7-1) (columnSum q7 (N7-1)) ∧
        carry (columnSum q7 (N7-1)) (N7-1) = 1 ∧
        nextWidth (columnSum q7 (N7-1)) (N7-1) = N7 ∧
        (∀ i : Nat, i < N7 →
          nextColumns (columnSum q7 (N7-1)) (N7-1) i = columnSum p7 N7 i) ∧
        [(columnSum q7 (N7-1)) 0,(columnSum q7 (N7-1)) 1,(columnSum q7 (N7-1)) 2] = [16,9,2+5*b7] ∧
        [carry (columnSum q7 (N7-1)) 0,carry (columnSum q7 (N7-1)) 1,carry (columnSum q7 (N7-1)) 2,carry (columnSum q7 (N7-1)) 3] = [0,1,1,0] ∧
        [carry (columnSum q7 (N7-1)) (N7-1),carry (columnSum q7 (N7-1)) ((N7-1)-1),carry (columnSum q7 (N7-1)) ((N7-1)-2),carry (columnSum q7 (N7-1)) ((N7-1)-3)] = [1,0,0,j7]))) ∧
          (u = 1 →
    ∃ r8 : Nat → Nat, ∃ N8 b8 c8 h8 : Nat,
      Canonical (orbit 196 (k-3)) r8 N8 ∧ Admissible N8 (columnSum r8 N8) ∧
      5 ≤ N8 ∧ carry (columnSum r8 N8) N8 = 1 ∧ N8+1 = M ∧
      nextWidth (columnSum r8 N8) N8 = M ∧
      (∀ i : Nat, i < M →
        nextColumns (columnSum r8 N8) N8 i = columnSum s M i) ∧
      b8 ≤ 1 ∧ c8 ≤ 1 ∧ h8 ≤ 1 ∧
      [columnSum r8 N8 0,columnSum r8 N8 1,columnSum r8 N8 2] = [15,2+9*b8,7+9*c8] ∧
      [carry (columnSum r8 N8) 0,carry (columnSum r8 N8) 1,
       carry (columnSum r8 N8) 2,carry (columnSum r8 N8) 3] = [0,1,b8,c8] ∧
      [carry (columnSum r8 N8) N8,carry (columnSum r8 N8) (N8-1),
       carry (columnSum r8 N8) (N8-2),carry (columnSum r8 N8) (N8-3)] = [1,b8,c8,h8])) := by
  obtain ⟨hW5,hk3,r,L,u,v,t,hL4,hLW,hcanR,hadmR,hnextR,hjoinR,
    hgrowR,hu,hv,ht,hprefixR,hlowR,hhighR,hcorr,hforced,hcorner4,
    hcorner5,hcorner6,hselected⟩ :=
    ThreeTenFourteenFiveNineContinuations.actual196_three_ten_fourteen_five_nine_continuations
      k W a d ha hcanon h0 h1 h2
  refine ⟨hW5,hk3,r,L,u,v,t,hL4,hLW,hcanR,hadmR,hnextR,hjoinR,
    hgrowR,hu,hv,ht,hprefixR,hlowR,hhighR,hcorr,hforced,hcorner4,
    hcorner5,hcorner6,?_⟩
  intro ha1
  obtain ⟨hvu,hW7,hk7,hk10,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,hbranch9,hbranch14,hbranch8⟩ :=
    hselected ha1
  refine ⟨hvu,hW7,hk7,hk10,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,hbranch9,?_,hbranch8⟩
  intro hu0 he1
  obtain ⟨hW8,hM7,p14,q14,r14,s14,h14,hh14,
    hcanP14,hadmP14,hngP14,hnextP14,hjoinP14,hpreP14,hlowP14,hhighP14,
    hcanQ14,hadmQ14,hngQ14,hnextQ14,hjoinQ14,hpreQ14,hlowQ14,hhighQ14,
    hcanR14,hadmR14,hgR14,hnextR14,hjoinR14,hpreR14,hlowR14,hhighR14,
    hcanS14,hadmS14,hngS14,hnextS14,hjoinS14,hpreS14,hlowS14,hhighS14,
    htail7⟩ := hbranch14 hu0 he1
  refine ⟨hW8,hM7,p14,q14,r14,s14,h14,hh14,
    hcanP14,hadmP14,hngP14,hnextP14,hjoinP14,hpreP14,hlowP14,hhighP14,
    hcanQ14,hadmQ14,hngQ14,hnextQ14,hjoinQ14,hpreQ14,hlowQ14,hhighQ14,
    hcanR14,hadmR14,hgR14,hnextR14,hjoinR14,hpreR14,hlowR14,hhighR14,
    hcanS14,hadmS14,hngS14,hnextS14,hjoinS14,hpreS14,hlowS14,hhighS14,?_⟩
  obtain ⟨r7,N7,hcanR7,hadmR7,hN4,hnextR7,hjoinR7,hcases7⟩ := htail7
  refine ⟨r7,N7,hcanR7,hadmR7,hN4,hnextR7,hjoinR7,?_⟩
  rcases hcases7 with hng7 | hg7
  · exact Or.inl hng7
  · rcases hg7 with ⟨hgR7,hNW,hN5,a7,b7,h7,ha7,hb7,hh7,
      hpre7,hlow7,hhigh7,hrest7⟩
    have hvalues := hpre7
    simp only [List.cons.injEq, and_true] at hvalues
    rcases hvalues with ⟨hr0,hr1,hr2⟩
    have hscuts := hhighS14
    simp only [List.cons.injEq, and_true] at hscuts
    have hs3 := zero_reflected_third_fourth_le_nine
      (columnSum s14 (M-1)) (M-1) hadmS14 (by omega) hscuts.2.2.2
    have hnext3 : nextColumns (columnSum r7 N7) N7 3 ≤ 9 := by
      rw [hjoinR7 3 (by omega)]
      exact hs3
    have hbits := small_next_fourth_selects_bits
      (k-7) N7 a7 b7 r7 hcanR7 hN5 ha7 hb7 hr0 hr1 hr2 hnext3
    exact Or.inr ⟨hgR7,hNW,hN5,a7,b7,h7,ha7,hb7,hh7,
      hpre7,hlow7,hhigh7,hbits.2,hrest7⟩

#print axioms actual196_fourteen_thirteen_fourteen_next_fourth_lower
#print axioms actual196_three_ten_fourteen_five_nine_growth_refinement

end P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineGrowthRefinement
