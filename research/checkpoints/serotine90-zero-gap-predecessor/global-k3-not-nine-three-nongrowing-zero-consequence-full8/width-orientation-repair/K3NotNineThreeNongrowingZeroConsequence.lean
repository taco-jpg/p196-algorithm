import P196.Direct196Nongrowth.K3NotNineEarlierHistoryResidual
import P196.Direct196Nongrowth.Double

/-!
SOURCE_ONLY_UNCOMPILED. Preserve the original eight-argument global domain
and the complete existing head/earlier-history result. The new consequent
uses the SAME explicitly supplied earlier witness with G0=11, three
nongrowth steps and G1=0. The guards are projected from the retained actual
profile; no caller guard, width, prefix or palindrome premise is added.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroConsequence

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

private theorem scalar_guard_nine_zero (t : Nat)
    (hg : DoubleLowGuard 9 0 t) : False := by
  unfold DoubleLowGuard at hg
  omega

private theorem scalar_zero_quotient (b : Nat)
    (hb : b≤1) : b/10=0 := by
  omega

private theorem scalar_nine_window (z b c : Nat)
    (he : z=9+c) (hz : (z+b)/10=0) : z=9 ∧ b=0 := by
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

private theorem scalar_first_emission (x y n : Nat)
    (hn : n≤1) (hc : (x+n)/10=1)
    (he : y=x%10+(x+n)%10) :
    (x=9 ∧ y=9) ∨ (10≤x ∧ y+20=2*x+n) := by
  by_cases hSmall : x≤9
  · left
    exact ⟨by omega,by omega⟩
  · right
    exact ⟨by omega,by omega⟩

private theorem scalar_zero_carry_upper (x b : Nat)
    (hc : (x+b)/10=0) : x≤9 := by
  omega

private theorem scalar_nine_to_nine (y b : Nat)
    (hc : (9+b)/10=0)
    (he : y=(9+1)%10+(9+b)%10) : y=9 := by
  omega

private theorem scalar_not_nine_small (x : Nat)
    (hx : x≤9) (hn : x≠9) : x≤8 := by
  omega

private theorem scalar_zero_later_emission (x y b : Nat)
    (hx : x≤8) (hb : b≤1)
    (he : y=(x+1)%10+(x+b)%10) : y=2*x+1+b := by
  omega

private theorem scalar_middle_small (y v b : Nat)
    (hv : v≤9) (he : v=2*y+1+b) : y≤4 := by
  omega

private theorem scalar_first_small (x y h : Nat)
    (hx : 10≤x) (hy : y≤4) (he : y+20=2*x+h) :
    x=10 ∨ x=11 ∨ x=12 := by
  omega

private theorem scalar_twelve_nine (y v h k : Nat)
    (he : y+20=24+h) (hy : y≤4)
    (hv : v≤9) (hev : v=2*y+1+k) : v=9 := by
  omega

/-- The literal ThirdData is kept intact. This assembly only uses small
linear implications and retains the reflected bits as explicit operands. -/
private theorem third_zero_bounds (x y v w h k j : Nat)
    (hd : ThirdData 7 15 10 1 0 0 x y v w h k j)
    (hNo : w≠9) : x=10 ∨ x=11 := by
  rcases hd with ⟨_hx,_hy,_hv,hh,hk,_hj,hcU,hU,hcT,hT,hcR,hR⟩
  change y=x%10+(x+h)%10 at hU
  change v=(y+1)%10+(y+k)%10 at hT
  change w=(v+1)%10+(v+j)%10 at hR
  have hY9 := scalar_zero_carry_upper y k hcT.symm
  have hV9 := scalar_zero_carry_upper v j hcR.symm
  have hVNotNine : v≠9 := by
    intro hNine
    have hw := scalar_nine_to_nine w j
      (by simpa only [hNine] using hcR.symm)
      (by simpa only [hNine] using hR)
    exact hNo hw
  have hYNotNine : y≠9 := by
    intro hNine
    have hv := scalar_nine_to_nine v k
      (by simpa only [hNine] using hcT.symm)
      (by simpa only [hNine] using hT)
    exact hVNotNine hv
  have hY8 := scalar_not_nine_small y hY9 hYNotNine
  have hVLinear := scalar_zero_later_emission y v k hY8 hk hT
  have hY4 := scalar_middle_small y v k hV9 hVLinear
  have hFirst := scalar_first_emission x y h hh hcU.symm hU
  rcases hFirst with hNine | hLarge
  · exact (hYNotNine hNine.2).elim
  · have hCases := scalar_first_small x y h hLarge.1 hY4 hLarge.2
    rcases hCases with hTen | hEleven | hTwelve
    · exact Or.inl hTen
    · exact Or.inr hEleven
    · have hRelation : y+20=24+h := by
        simpa only [hTwelve] using hLarge.2
      exact (hVNotNine (scalar_twelve_nine y v h k
        hRelation hY4 hV9 hVLinear)).elim

/-- Original8 with every SAME earlier witness retained. The G1=0 arm gets
a forward exclusion and a necessary incoming third-column restriction. -/
theorem global_not_nine_three_nongrowing_zero_consequence
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (ExistingHeadRefinement t ell W d e g ∧
      ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2≠9 ∧
        (columnSum p L 2=10 ∨ columnSum p L 2=11) := by
  have hOld := global_not_nine_earlier_history t ell W d e g hCommon hK3
  refine ⟨hOld,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero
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
  have hNoNine : columnSum g W 2≠9 := by
    intro hNine
    change G 2=9 at hNine
    have hGLow3 : carry G 3=0 := by
      change (G 2+carry G 2)/10=0
      rw [hNine,hGLow2]
      rfl
    have hEG2 := hfull.previous.original.entry.incoming_columns 2 (index_two_lt ell hEll3)
    change nextColumns G W 2=E 2 at hEG2
    have hGrowing := next_column_overflow_interior G W 2
      (by decide) (index_two_lt W hW3) hGsym hgrow
    rw [hEG2,hGLow3,index_two_add W hW3,hGBack1,hNine,hZero,hGLow2] at hGrowing
    have hRelation : E 2=9+carry G (W-2) := by
      simpa only [Nat.zero_add,Nat.add_zero,Nat.mul_zero] using hGrowing
    have hEBackEq := (folded_carry_transition E ell 2
      (index_two_lt ell hEll3) hEsym).2
    rw [index_one_two ell,hEBack2] at hEBackEq
    obtain ⟨hENine,hENextBack⟩ := scalar_nine_window
      (E 2) (carry E (ell-3)) (carry G (W-2)) hRelation hEBackEq.symm
    have hGuard2 := (hProfile.three (by rfl) 2 (index_two_lt ell hEll3)).1
    change DoubleLowGuard (E 2)
      (carry E 2+carry E (ell-1-2))
      (carry (nextColumns E ell) 2+carry (nextColumns E ell) (ell-1-2)) at hGuard2
    rw [hENine,hELow2,index_one_two ell,hENextBack] at hGuard2
    exact scalar_guard_nine_zero _ hGuard2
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
  have hQNotNine : Q u L 2≠9 := by
    rw [hQMap 2 (index_two_lt L hL3)]
    exact hNoNine
  exact ⟨hNoNine,third_zero_bounds (u 2) (T u L 2) (R u L 2) (Q u L 2)
    (carry u (L-3)) (carry (T u L) (L-3)) (carry (R u L) (L-3)) hThird hQNotNine⟩

#print axioms global_not_nine_three_nongrowing_zero_consequence
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroConsequence
