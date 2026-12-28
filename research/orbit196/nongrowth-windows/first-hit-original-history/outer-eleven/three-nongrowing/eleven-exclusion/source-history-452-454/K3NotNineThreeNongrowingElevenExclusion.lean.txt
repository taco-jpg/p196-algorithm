import P196.Direct196Nongrowth.K3NotNineEarlierHistoryResidual
import P196.Direct196Nongrowth.IncomingOneEightThirdUpper

/-!
SOURCE_ONLY_UNCOMPILED. Preserve the complete original eight-argument global
domain and the complete existing earlier-history result. The new consequent
uses every SAME earlier canonical witness, with outer11 and three nongrowth
steps explicit. Only the G1=11 complement is removed.
The actual forward restriction is reused from ExistingHeadRefinement;
no selected original13 prefix or extra guard is assumed.
-/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingElevenExclusion

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineHeadRefinement
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
open P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn
open P196.Actual196NongrowthAdjacency.OuterElevenConsequence
open P196.Direct196Nongrowth.IncomingOneEightThirdUpper

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_support_eleven (a b c h k j : Nat)
    (hs : Support a b c 11 h k j) :
    a=8 ∧ b=17 ∧ c=15 ∧ h=1 ∧ k=1 ∧ j=1 := by
  rcases hs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals rcases hc with ⟨ha,hb,hc,hz,hh,hk,hj⟩
  all_goals omega

private theorem scalar_head_eleven (x z y : Nat)
    (hs : HeadCases 11 11 x z y) :
    x=2 ∧ z=4 := by
  unfold HeadCases at hs
  omega

private theorem scalar_carry_one_lower (x c : Nat)
    (hc : c≤1) (he : (x+c)/10=1) :
    9≤x := by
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

private theorem scalar_later_emission (x y n : Nat)
    (hx : x≤18) (hn : n≤1) (hc : (x+n)/10=1)
    (he : y=(x+1)%10+(x+n)%10) :
    (x=9 ∧ y=0) ∨ (10≤x ∧ y+19=2*x+n) := by
  by_cases hSmall : x≤9
  · left
    exact ⟨by omega,by omega⟩
  · right
    exact ⟨by omega,by omega⟩

private theorem scalar_nine_zero_false (x : Nat)
    (hx : 9≤x) (hZero : x=0) : False := by
  omega

private theorem scalar_fourteen_nine_false (x : Nat)
    (hx : 14≤x) (hNine : x=9) : False := by
  omega

private theorem scalar_middle_lower (y v k : Nat)
    (hk : k≤1) (hv : 9≤v) (he : v+19=2*y+k) :
    14≤y := by
  omega

private theorem scalar_first_lower (x y n : Nat)
    (hn : n≤1) (hy : 14≤y) (he : y+20=2*x+n) :
    17≤x := by
  omega

private theorem scalar_middle_upper (y n : Nat)
    (hn : n≤1) (he : y+20=2*17+n) :
    y≤15 := by
  omega

private theorem scalar_third_upper (y v k : Nat)
    (hk : k≤1) (hy : y≤15) (he : v+19=2*y+k) :
    v≤12 := by
  omega

private theorem scalar_final_upper (v w j : Nat)
    (hj : j≤1) (hv : v≤12) (he : w+19=2*v+j) :
    w≤6 := by
  omega

private theorem scalar_forward_small_false (z : Nat)
    (hz : z=7 ∨ z=16) (hSmall : z≤6) : False := by
  omega

private theorem scalar_remove_eleven (z : Nat)
    (hz : Remaining z) (hNo : z≠11) :
    z∈[0,2,3,9,14] := by
  simp only [Remaining, List.mem_cons, List.mem_singleton] at hz
  simp only [List.mem_cons, List.mem_singleton]
  omega

/-- Reuse the literal physical ThirdData. The assembly keeps all three
reflected bits and uses only small local scalar implications. -/
private theorem third_eleven_bounds (x y v w h k j : Nat)
    (hd : ThirdData 8 17 15 1 1 1 x y v w h k j) :
    17≤x ∧ (x=17 → w≤6) := by
  rcases hd with ⟨_hx,hy,hv,hh,hk,hj,hcU,hU,hcT,hT,hcR,hR⟩
  change y=x%10+(x+h)%10 at hU
  change v=(y+1)%10+(y+k)%10 at hT
  change w=(v+1)%10+(v+j)%10 at hR
  have hV9 := scalar_carry_one_lower v j hj hcR.symm
  have hMiddle := scalar_later_emission y v k hy hk hcT.symm hT
  have hMiddleLarge : 10≤y ∧ v+19=2*y+k := by
    rcases hMiddle with hNine | hLarge
    · exact (scalar_nine_zero_false v hV9 hNine.2).elim
    · exact hLarge
  have hY14 := scalar_middle_lower y v k hk hV9 hMiddleLarge.2
  have hFirst := scalar_first_emission x y h hh hcU.symm hU
  have hFirstLarge : 10≤x ∧ y+20=2*x+h := by
    rcases hFirst with hNine | hLarge
    · exact (scalar_fourteen_nine_false y hY14 hNine.2).elim
    · exact hLarge
  have hX17 := scalar_first_lower x y h hh hY14 hFirstLarge.2
  refine ⟨hX17,?_⟩
  intro hSeventeen
  have hYrel : y+20=2*17+h := by
    simpa only [hSeventeen] using hFirstLarge.2
  have hY15 := scalar_middle_upper y h hh hYrel
  have hV12 := scalar_third_upper y v k hk hY15 hMiddleLarge.2
  have hLast := scalar_later_emission v w j hv hj hcR.symm hR
  rcases hLast with hNine | hLarge
  · simpa only [hNine.2] using (show (0 : Nat)≤6 from by decide)
  · exact scalar_final_upper v w j hj hV12 hLarge.2

/-- Retain the complete original global result. The new restriction uses the
SAME canonical history and removes only11 from its outer11/three-NG arm. -/
theorem global_not_nine_three_nongrowing_without_eleven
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
      columnSum g W 1∈[0,2,3,9,14] := by
  have hOld := global_not_nine_earlier_history t ell W d e g hCommon hK3
  refine ⟨hOld,?_⟩
  intro p L hHistory hEleven hcU hcT hcR
  let u := columnSum p L
  rcases hHistory with ⟨hp,hL,hWidth,hMap,_hFive,_hFour,_hOuter,hFuture⟩
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hp
  have hResidual := hFuture hEleven hcU hcT hcR
  have hNoEleven : columnSum g W 1≠11 := by
    intro hNextEleven
    have hHeads := hOld.1.1
    rw [hEleven,hNextEleven] at hHeads
    obtain ⟨hE0,hE1⟩ := scalar_head_eleven
      (columnSum e ell 0) (columnSum e ell 1) (columnSum d ell 0) hHeads
    have hForward : columnSum g W 2=7 ∨ columnSum g W 2=16 :=
      (hOld.1.2.1 hE0 hE1).1
    have hCT : carry (nextColumns u L) L=0 := hcT
    have hCR : carry (nextColumns (nextColumns u L) L) L=0 := hcR
    have hWidthZero : (iterPairs u L 3).1=L := by
      simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]
    have hWL : W=L := by omega
    have hQMap : ∀ i, i<L → Q u L i=columnSum g W i := by
      intro i hi
      have hm := hMap i (by omega)
      simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm
    have hQEleven : Q u L 0=11 := (hQMap 0 (by omega)).trans hEleven
    have hQNext : Q u L 1=11 := (hQMap 1 (by omega)).trans hNextEleven
    have hU0 : u 0=1 :=
      (outer_chain u L hu (by omega) hcU hcT hcR hQEleven).1
    have hAllowed : Allowed (Q u L 1) := by
      rw [hQNext]
      decide
    have hData : ScalarData (u 1) (T u L 1) (R u L 1) (Q u L 1)
        (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) := by
      rcases second_column_data u L hu (by omega) hcU hcT hcR hQEleven with
        ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg⟩
      exact ⟨ha,hb,hc,hh,hk,hj,h0,he,h1,hf,h2,hg,hAllowed⟩
    have hSupport := (scalar_support_iff _ _ _ _ _ _ _).mp hData
    rw [hQNext] at hSupport
    obtain ⟨hU1,hT1,hR1,hUBack,hTBack,hRBack⟩ := scalar_support_eleven
      (u 1) (T u L 1) (R u L 1)
      (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2)) hSupport
    have hThird : ThirdData (u 1) (T u L 1) (R u L 1)
        (carry u (L-2)) (carry (T u L) (L-2)) (carry (R u L) (L-2))
        (u 2) (T u L 2) (R u L 2) (Q u L 2)
        (carry u (L-3)) (carry (T u L) (L-3)) (carry (R u L) (L-3)) :=
      third_column_data u L hu (by omega) hcU hcT hcR hQEleven
    rw [hU1,hT1,hR1,hUBack,hTBack,hRBack] at hThird
    have hBounds := third_eleven_bounds (u 2) (T u L 2) (R u L 2) (Q u L 2)
      (carry u (L-3)) (carry (T u L) (L-3)) (carry (R u L) (L-3)) hThird
    obtain ⟨a,N,ha,hLower,_⟩ :=
      DecimalWidthGrowth.numeric196_width_bounds (t-7)
    have ht : 110≤t := hCommon.1
    have hN : 3≤N := by omega
    let A := columnSum a N
    have hA : Admissible N A :=
      NormalizationBridge.canonical_admissible (orbit 196 (t-7)) a N ha
    have hpStep : Canonical (step (orbit 196 (t-7))) p L := by
      change Canonical (orbit 196 (t-7+1)) p L
      rw [show t-7+1=t-6 by omega]
      exact hp
    obtain ⟨b,hb,hRep⟩ := representation_next
      (orbit 196 (t-7)) a A N ha (fun _ _ => rfl)
    obtain ⟨hNL,hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
      (step (orbit 196 (t-7))) b p (nextWidth A N) L hb hpStep
    have hActualMap : ∀ i, i<L → nextColumns A N i=u i := by
      intro i hi
      exact (hRep i (by omega)).symm.trans (hSame i (by omega))
    have hUpper := incoming_one_eight_third_upper A N hA hN
      ((hActualMap 0 (by omega)).trans hU0)
      ((hActualMap 1 (by omega)).trans hU1)
    rw [hActualMap 2 (by omega)] at hUpper
    have hUSeventeen : u 2=17 := Nat.le_antisymm hUpper hBounds.1
    have hSmall := hBounds.2 hUSeventeen
    rw [hQMap 2 (by omega)] at hSmall
    exact scalar_forward_small_false (columnSum g W 2) hForward hSmall
  exact scalar_remove_eleven (columnSum g W 1) hResidual.1 hNoEleven

#print axioms global_not_nine_three_nongrowing_without_eleven

end Direct196Nongrowth.K3NotNineThreeNongrowingElevenExclusion
