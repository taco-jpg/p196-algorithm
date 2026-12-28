import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroConsequence

/-!
SOURCE_ONLY_UNCOMPILED. Retain the complete corrected original8 parent.
The two U2 inlets remain conditional conclusions over the SAME retained
earlier witness. Existing physical guards at E1/E2 supply the new finite
sets; no caller guard, width, prefix or palindrome premise is added.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroSecondCoefficients

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineHeadRefinement
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
open P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Direct196Nongrowth.K3NotNineThreeNongrowingZeroConsequence

private theorem scalar_support_zero (a b c h k j : Nat)
    (hs : Support a b c 0 h k j) :
    a=7 ∧ b=15 ∧ c=10 ∧ h=1 ∧ k=0 ∧ j=0 := by
  rcases hs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals rcases hc with ⟨ha,hb,hc,hz,hh,hk,hj⟩
  all_goals omega

private theorem scalar_head_zero (x z y : Nat)
    (hs : HeadCases 11 0 x z y) : x=2 ∧ z=2 := by
  unfold HeadCases at hs
  omega

private theorem scalar_guard_two (s t : Nat)
    (hg : DoubleLowGuard 2 s t) : s=0 := by
  unfold DoubleLowGuard at hg
  omega

private theorem scalar_zero_quotient (b : Nat)
    (hb : b≤1) : b/10=0 := by
  omega

private theorem index_one_lt (N : Nat) (hN : 3≤N) : 1<N := by
  omega

private theorem index_two_lt (N : Nat) (hN : 3≤N) : 2<N := by
  omega

private theorem index_one_one (N : Nat) : N-1-1=N-2 := by
  omega

private theorem index_one_two (N : Nat) : N-1-2=N-3 := by
  omega

private theorem index_two_add (N : Nat) (hN : 3≤N) : N-2+1=N-1 := by
  omega

private theorem second_ten_first (y h : Nat)
    (hh : h≤1) (he : y=10%10+(10+h)%10) :
    y=h ∧ y≤3 := by
  omega

private theorem second_eleven_first (y h : Nat)
    (hh : h≤1) (he : y=11%10+(11+h)%10) :
    y=2+h ∧ y≤3 := by
  omega

private theorem second_middle_linear (y v k : Nat)
    (hy : y≤3) (hk : k≤1)
    (he : v=(y+1)%10+(y+k)%10) :
    v=2*y+1+k ∧ v≤8 := by
  omega

private theorem second_last_linear (v w j : Nat)
    (hv : v≤8) (hj : j≤1)
    (he : w=(v+1)%10+(v+j)%10) : w=2*v+1+j := by
  omega

private theorem second_ten_middle (y v h k : Nat)
    (hh : h≤1) (hk : k≤1)
    (hy : y=h) (hv : v=2*y+1+k) : 1≤v ∧ v≤4 := by
  omega

private theorem second_eleven_middle (y v h k : Nat)
    (hh : h≤1) (hk : k≤1)
    (hy : y=2+h) (hv : v=2*y+1+k) : 5≤v ∧ v≤8 := by
  omega

private theorem second_ten_last (v w j : Nat)
    (hv : 1≤v ∧ v≤4) (hj : j≤1)
    (he : w=2*v+1+j) : 3≤w ∧ w≤10 := by
  omega

private theorem second_eleven_last (v w j : Nat)
    (hv : 5≤v ∧ v≤8) (hj : j≤1)
    (he : w=2*v+1+j) : 11≤w ∧ w≤18 := by
  omega

/-- Reuse the literal physical ThirdData; the two branch inlets stay in
the result. No independent choices of reflected carries are introduced. -/
private theorem second_third_ranges (x y v w h k j : Nat)
    (hd : ThirdData 7 15 10 1 0 0 x y v w h k j) :
    (x=10 → 3≤w ∧ w≤10) ∧
    (x=11 → 11≤w ∧ w≤18) := by
  rcases hd with ⟨_hx,_hy,_hv,hh,hk,hj,_hcU,hU,_hcT,hT,_hcR,hR⟩
  change y=x%10+(x+h)%10 at hU
  change v=(y+1)%10+(y+k)%10 at hT
  change w=(v+1)%10+(v+j)%10 at hR
  constructor
  · intro hTen
    have hFirst := second_ten_first y h hh (by simpa only [hTen] using hU)
    have hMiddle := second_middle_linear y v k hFirst.2 hk hT
    have hLast := second_last_linear v w j hMiddle.2 hj hR
    exact second_ten_last v w j
      (second_ten_middle y v h k hh hk hFirst.1 hMiddle.1) hj hLast
  · intro hEleven
    have hFirst := second_eleven_first y h hh (by simpa only [hEleven] using hU)
    have hMiddle := second_middle_linear y v k hFirst.2 hk hT
    have hLast := second_last_linear v w j hMiddle.2 hj hR
    exact second_eleven_last v w j
      (second_eleven_middle y v h k hh hk hFirst.1 hMiddle.1) hj hLast

private theorem second_growing_split (g e c b n : Nat)
    (hg : g≤18) (hn : n≤1) (hNo : g≠9)
    (hLow : c=g/10) (hBack : b=(g+n)/10)
    (hBalance : e+10*c=g+b) :
    (g≤8 ∧ e=g) ∨ (10≤g ∧ e+9=g) := by
  by_cases hs : g≤8
  · exact Or.inl ⟨hs,by omega⟩
  · have hl : 10≤g := by omega
    exact Or.inr ⟨hl,by omega⟩

private theorem second_positive (g e : Nat)
    (hg : 3≤g)
    (hSplit : (g≤8 ∧ e=g) ∨ (10≤g ∧ e+9=g)) : 1≤e := by
  omega

/-- Reuse the literal ThreeProfile exclusions for three and eight.
Only the coefficient-nine zero-window consequence is assembled here. -/
private theorem second_guarded_e (e b t : Nat)
    (hPos : 1≤e) (hWindow : (e+b)/10=0)
    (hThree : e≠3) (hEight : e≠8)
    (hGuard : DoubleLowGuard e b t) :
    e=1 ∨ e=2 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 := by
  have hBound : e≤9 := by omega
  have hNoNine : e≠9 := by
    intro hNine
    have hBack : b=0 := by omega
    have hNineGuard : DoubleLowGuard 9 0 t := by
      simpa only [hNine,hBack] using hGuard
    have hCases := (double_guard_nine 0 t).mp hNineGuard
    omega
  omega

private theorem second_ten_filter (g e : Nat)
    (hRange : 3≤g ∧ g≤10)
    (hSplit : (g≤8 ∧ e=g) ∨ (10≤g ∧ e+9=g))
    (hE : e=1 ∨ e=2 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7) :
    g=4 ∨ g=5 ∨ g=6 ∨ g=7 ∨ g=10 := by
  omega

private theorem second_eleven_filter (g e : Nat)
    (hRange : 11≤g ∧ g≤18)
    (hSplit : (g≤8 ∧ e=g) ∨ (10≤g ∧ e+9=g))
    (hE : e=1 ∨ e=2 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7) :
    g=11 ∨ g=13 ∨ g=14 ∨ g=15 ∨ g=16 := by
  omega

/-- The SAME G1=0 arm has two correlated second-coefficient sets and a
six-value E2 set. The full parent result is retained as the first conjunct. -/
theorem global_not_nine_three_nongrowing_zero_second_coefficients
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ((ExistingHeadRefinement t ell W d e g ∧
      ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2≠9 ∧
        (columnSum p L 2=10 ∨ columnSum p L 2=11)) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      (columnSum p L 2=10 → columnSum g W 2=4 ∨ columnSum g W 2=5 ∨
        columnSum g W 2=6 ∨ columnSum g W 2=7 ∨ columnSum g W 2=10) ∧
      (columnSum p L 2=11 → columnSum g W 2=11 ∨ columnSum g W 2=13 ∨
        columnSum g W 2=14 ∨ columnSum g W 2=15 ∨ columnSum g W 2=16) ∧
      (columnSum e ell 2=1 ∨ columnSum e ell 2=2 ∨
        columnSum e ell 2=4 ∨ columnSum e ell 2=5 ∨
        columnSum e ell 2=6 ∨ columnSum e ell 2=7) := by
  have hParent := global_not_nine_three_nongrowing_zero_consequence
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero
  have hBase := hParent.2 p L hHistory hEleven hcU hcT hcR hZero
  have hOld := hParent.1
  let u := columnSum p L
  rcases hHistory with ⟨hp,hL,hWidth,hMap,_hFive,_hFour,_hOuter,_hFuture⟩
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hp
  have hCT : carry (nextColumns u L) L=0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L=0 := hcR
  have hWidthZero : (iterPairs u L 3).1=L := by
    simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]
  have hWL : W=L := hWidth.symm.trans hWidthZero
  have hL3 : 3≤L := Nat.le_trans (by decide : 3≤29) hL
  have hW3 : 3≤W := by simpa only [hWL] using hL3
  have hQMap : ∀ i, i<L → Q u L i=columnSum g W i := by
    intro i hi
    have hm := hMap i (by simpa only [hWL] using hi)
    simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm
  have hHeads := hOld.1.1
  rw [hEleven,hZero] at hHeads
  obtain ⟨hE0,hE1⟩ := scalar_head_zero
    (columnSum e ell 0) (columnSum e ell 1) (columnSum d ell 0) hHeads
  rcases hK3 with ⟨_hFinal,_hLow,hg,hgrow,_hLater,hfull,_hNotNine⟩
  let G := columnSum g W
  let E := columnSum e ell
  change G 0=11 at hEleven
  change G 1=0 at hZero
  change E 0=2 at hE0
  change E 1=2 at hE1
  change carry G W=1 at hgrow
  have hProfile := hfull.previous.original.entry.full.profiled
  have hIncomingWidth := hfull.previous.original.entry.incoming_width
  have hEll3 : 3≤ell := by
    rw [← hIncomingWidth]
    exact Nat.le_trans hW3 (Nat.le_succ W)
  have hGbound : ∀ i, i<W → G i≤18 := columnSum_bounded g W hg.2.1
  have hGsym : ∀ i, i<W → G i=G (W-1-i) := columnSum_symmetric g W
  have hEsym : ∀ i, i<ell → E i=E (ell-1-i) := columnSum_symmetric e ell
  have hGLow1 : carry G 1=1 := by
    change (G 0+carry G 0)/10=1
    rw [hEleven]
    rfl
  have hGLow2 : carry G 2=0 := by
    change (G 1+carry G 1)/10=0
    rw [hZero,hGLow1]
    rfl
  have hELow1 : carry E 1=0 := by
    change (E 0+carry E 0)/10=0
    rw [hE0]
    rfl
  have hELow2 : carry E 2=0 := by
    change (E 1+carry E 1)/10=0
    rw [hE1,hELow1]
    rfl
  have hGInnerBound := carry_bounded G W hGbound (W-2) (Nat.sub_le W 2)
  have hGBackEq := (folded_carry_transition G W 1 (index_one_lt W hW3) hGsym).2
  rw [index_one_one W,hZero] at hGBackEq
  simp only [Nat.zero_add] at hGBackEq
  have hGBack1 : carry G (W-1)=0 :=
    hGBackEq.trans (scalar_zero_quotient (carry G (W-2)) hGInnerBound)
  have hGuard1 := (hProfile.three (by rfl) 1 (index_one_lt ell hEll3)).1
  change DoubleLowGuard (E 1)
    (carry E 1+carry E (ell-1-1))
    (carry (nextColumns E ell) 1+carry (nextColumns E ell) (ell-1-1)) at hGuard1
  rw [hE1,hELow1,index_one_one ell] at hGuard1
  have hESum := scalar_guard_two _ _ hGuard1
  have hEBack2 : carry E (ell-2)=0 := (Nat.add_eq_zero.mp hESum).2
  have hQEleven : Q u L 0=11 :=
    (hQMap 0 hu.1).trans hEleven
  have hQZero : Q u L 1=0 :=
    (hQMap 1 (index_one_lt L hL3)).trans hZero
  have hAllowed : Allowed (Q u L 1) := by
    simp [Allowed,hQZero]
  have hData : ScalarData (u 1) (T u L 1) (R u L 1) (Q u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) := by
    rcases second_column_data u L hu hL3 hcU hcT hcR hQEleven with
      ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg⟩
    exact ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg,hAllowed⟩
  have hSupport := (scalar_support_iff _ _ _ _ _ _ _).mp hData
  rw [hQZero] at hSupport
  obtain ⟨hU1,hT1,hR1,hUBack,hTBack,hRBack⟩ := scalar_support_zero
    (u 1) (T u L 1) (R u L 1)
    (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) hSupport
  have hThird : ThirdData (u 1) (T u L 1) (R u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2))
      (u 2) (T u L 2) (R u L 2) (Q u L 2)
      (carry u (L-3)) (carry (T u L) (L-3)) (carry (R u L) (L-3)) :=
    third_column_data u L hu hL3 hcU hcT hcR hQEleven
  rw [hU1,hT1,hR1,hUBack,hTBack,hRBack] at hThird
  have hRanges := second_third_ranges (u 2) (T u L 2) (R u L 2) (Q u L 2)
    (carry u (L-3)) (carry (T u L) (L-3)) (carry (R u L) (L-3)) hThird
  have hTenRange : u 2=10 → 3≤G 2 ∧ G 2≤10 := by
    intro hTen
    have hr := hRanges.1 hTen
    rw [hQMap 2 (index_two_lt L hL3)] at hr
    exact hr
  have hElevenRange : u 2=11 → 11≤G 2 ∧ G 2≤18 := by
    intro hEleven2
    have hr := hRanges.2 hEleven2
    rw [hQMap 2 (index_two_lt L hL3)] at hr
    exact hr
  have hMinimum : 3≤G 2 := by
    rcases hBase.2 with hTen | hEleven2
    · exact (hTenRange hTen).1
    · exact Nat.le_trans (by decide : 3≤11) (hElevenRange hEleven2).1
  have hGLow3 : carry G 3=G 2/10 := by
    change (G 2+carry G 2)/10=G 2/10
    rw [hGLow2,Nat.add_zero]
  have hGNextBack := carry_bounded G W hGbound (W-3) (Nat.sub_le W 3)
  have hGBack2 := (folded_carry_transition G W 2
    (index_two_lt W hW3) hGsym).2
  rw [index_one_two W] at hGBack2
  have hEG2 := hfull.previous.original.entry.incoming_columns 2 (index_two_lt ell hEll3)
  change nextColumns G W 2=E 2 at hEG2
  have hGrowing := next_column_overflow_interior G W 2
    (by decide) (index_two_lt W hW3) hGsym hgrow
  rw [hEG2,index_two_add W hW3,hGBack1,hZero,hGLow2] at hGrowing
  have hRelation : E 2+10*carry G 3=G 2+carry G (W-2) := by
    simpa only [Nat.zero_add,Nat.add_zero] using hGrowing
  have hSplit := second_growing_split (G 2) (E 2) (carry G 3)
    (carry G (W-2)) (carry G (W-3))
    (hGbound 2 (index_two_lt W hW3)) hGNextBack hBase.1
    hGLow3 hGBack2 hRelation
  have hPositive := second_positive (G 2) (E 2) hMinimum hSplit
  have hEBackEq := (folded_carry_transition E ell 2
    (index_two_lt ell hEll3) hEsym).2
  rw [index_one_two ell,hEBack2] at hEBackEq
  have hProfile2 := hProfile.three (by rfl) 2 (index_two_lt ell hEll3)
  have hENotThree : E 2≠3 := hProfile2.2.2.1
  have hENotEight : E 2≠8 := hProfile2.2.2.2.1
  have hGuard2 := hProfile2.1
  change DoubleLowGuard (E 2)
    (carry E 2+carry E (ell-1-2))
    (carry (nextColumns E ell) 2+carry (nextColumns E ell) (ell-1-2)) at hGuard2
  rw [hELow2,index_one_two ell] at hGuard2
  simp only [Nat.zero_add] at hGuard2
  have hESet := second_guarded_e (E 2) (carry E (ell-3))
    (carry (nextColumns E ell) 2+carry (nextColumns E ell) (ell-3))
    hPositive hEBackEq.symm hENotThree hENotEight hGuard2
  refine ⟨?_,?_,hESet⟩
  · intro hTen
    exact second_ten_filter (G 2) (E 2) (hTenRange hTen) hSplit hESet
  · intro hEleven2
    exact second_eleven_filter (G 2) (E 2) (hElevenRange hEleven2) hSplit hESet

#print axioms global_not_nine_three_nongrowing_zero_second_coefficients
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroSecondCoefficients
