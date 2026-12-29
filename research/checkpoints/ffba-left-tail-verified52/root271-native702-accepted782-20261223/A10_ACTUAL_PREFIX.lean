import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenA10PrefixCertificate
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenSixCellRows
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourBadSevenActualExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourHighSevenA16ActualExclusion

/-! The seeded finite A10 cover is applied to the SAME complete maps.
P's four-cell seed is derived from the existing six-cell classification.
The entire original low-three physical return remains the first conjunct.
No terminal checker, added cap premise, or physical-realization converse.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourLowNineActualRestriction
open PhaseTwentyFourHighSevenA16ActualExclusion
open PhaseTwentyTwentyFourHighSevenSixCellRows
open PhaseSixteenTwentyFourBadSevenActualExclusion
open PhaseTwentyTwentyFourHighSevenA10PrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourHighSevenA10ActualPrefix

theorem p7336_of_six_rows
    (P A : List Nat) (hA4 : A.take 4=a10Four)
    (hRows : (P.take 4,A.take 5)∈highSevenSixRowsFive) :
    P.take 4=p7336 := by
  have reject (q : List Nat) (hq : q.take 4≠a10Four)
      (hEq : A.take 5=q) : False := by
    have hCut := congrArg (fun xs : List Nat => xs.take 4) hEq
    have hMin : min (4:Nat) 5=4 := by decide
    have hEq4 : A.take 4=q.take 4 := by
      simpa only [List.take_take,hMin] using hCut
    exact hq (hEq4.symm.trans hA4)
  simp only [highSevenSixRowsFive,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hRows
  rcases hRows with ⟨hp,_⟩|⟨_,ha⟩|⟨_,ha⟩|⟨_,ha⟩|⟨_,ha⟩
  · exact hp
  · exact False.elim (reject [7,10,10,14,16] (by decide) ha)
  · exact False.elim (reject [7,10,10,12,7] (by decide) ha)
  · exact False.elim (reject [7,10,10,16,12] (by decide) ha)
  · exact False.elim (reject [7,10,10,16,17] (by decide) ha)

theorem three_words_nine_prefix
    (X T W Y : List Nat) (hWords : LowThreeCompleteWords X T W Y) :
    ∃ ys V, ys∈a10LowThreeNineTargets ∧ X=ys++V := by
  cases W with
  | nil =>
    rcases hWords.2 with ⟨_,hw⟩|⟨_,hw⟩|⟨_,hw⟩
    · exact False.elim ((by decide : ¬((0:Nat)=10 ∨ 0=11)) hw)
    · exact False.elim
        ((by decide : ¬((0:Nat)=9 ∨ 0=10 ∨ 0=14 ∨ 0=15)) hw)
    · exact False.elim ((by decide : ¬((0:Nat)=9 ∨ 0=10)) hw)
  | cons w V =>
    rcases hWords.2 with ⟨hX,hw⟩|⟨hX,hw⟩|⟨hX,hw⟩
    · have hw' : w=10 ∨ w=11 := by
        simpa only [List.headD_cons] using hw
      rcases hw' with rfl|rfl
      · refine ⟨[7,12,12,9,5,2,1,3,10],V,by decide,?_⟩
        simpa only [List.cons_append,List.nil_append] using hX
      · refine ⟨[7,12,12,9,5,2,1,3,11],V,by decide,?_⟩
        simpa only [List.cons_append,List.nil_append] using hX
    · have hw' : w=9 ∨ w=10 ∨ w=14 ∨ w=15 := by
        simpa only [List.headD_cons] using hw
      rcases hw' with rfl|rfl|rfl|rfl
      · refine ⟨[7,12,12,9,5,2,5,13,9],V,by decide,?_⟩
        simpa only [List.cons_append,List.nil_append] using hX
      · refine ⟨[7,12,12,9,5,2,5,13,10],V,by decide,?_⟩
        simpa only [List.cons_append,List.nil_append] using hX
      · refine ⟨[7,12,12,9,5,2,5,13,14],V,by decide,?_⟩
        simpa only [List.cons_append,List.nil_append] using hX
      · refine ⟨[7,12,12,9,5,2,5,13,15],V,by decide,?_⟩
        simpa only [List.cons_append,List.nil_append] using hX
    · have hw' : w=9 ∨ w=10 := by
        simpa only [List.headD_cons] using hw
      rcases hw' with rfl|rfl
      · refine ⟨[7,12,12,9,5,6,11,7,9],V,by decide,?_⟩
        simpa only [List.cons_append,List.nil_append] using hX
      · refine ⟨[7,12,12,9,5,6,11,7,10],V,by decide,?_⟩
        simpa only [List.cons_append,List.nil_append] using hX

theorem head_thirteen_seed (S : List Nat) (h : S.headD 0=13) :
    ∃ T, S=[13]++T := by
  cases S with
  | nil =>
    exact False.elim ((by decide : (0:Nat)≠13) h)
  | cons x T =>
    have hx : x=13 := h
    exact ⟨T,by simp only [hx,List.cons_append,List.nil_append]⟩

theorem a10_seed_one (A : List Nat) (hA4 : A.take 4=a10Four) :
    ∃ T, A=7::T := by
  refine ⟨[10,10,10]++A.drop 4,?_⟩
  have hWord := (List.take_append_drop 4 A).symm
  simpa only [hA4,a10Four,List.cons_append,List.nil_append] using hWord

theorem complete_low_three_A10_forces_A7
    (S A P ys V : List Nat) (hy : ys∈a10LowThreeNineTargets)
    (hS : bounded S) (hA : bounded A) (hP : bounded P)
    (hGS : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hGA : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hSr : exitCarry S.reverse 0=1)
    (hAr : exitCarry A.reverse 1=0)
    (hPr : exitCarry P.reverse 1=0)
    (hSeedS : ∃ T, S=[13]++T)
    (hP4 : P.take 4=p7336) (hA4 : A.take 4=a10Four)
    (h20 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
      A++[16])
    (h22 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
      10::P)
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      (ys++V)++[4]) :
    A.take 7=a10Seven := by
  have hys9 : ys.length=9 := (a10_nine_target_properties ys hy).1
  have h20len := congrArg List.length h20
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h20len
  simp only [List.length_append,List.length_cons,List.length_nil] at h20len
  have h22len := congrArg List.length h22
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h22len
  simp only [List.length_append,List.length_cons,List.length_nil] at h22len
  have h24len := congrArg List.length h24
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h24len
  simp only [List.length_append,List.length_cons,List.length_nil,hys9] at h24len
  have hP9 : 9≤P.length := by omega
  have hA9 : 9≤A.length := by omega
  have hS9 : 9≤S.length := by omega
  have hp8 : (P.take 8).length=8 := List.length_take_of_le (by omega)
  have ha9 : (A.take 9).length=9 := List.length_take_of_le hA9
  have hSeedP : ∃ T, P=p7336++T := by
    refine ⟨P.drop 4,?_⟩
    simpa only [hP4] using (List.take_append_drop 4 P).symm
  have hSeedA : ∃ T, A=a10Four++T := by
    refine ⟨A.drop 4,?_⟩
    simpa only [hA4] using (List.take_append_drop 4 A).symm
  have hSinv : S.take 9∈inv (A.take 9) [13] 1 1 0 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
        (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
        A.take 9++(A.drop 9++[16]) := by
      rw [h20,←List.append_assoc,List.take_append_drop]
    have hm := full_padded_prefix_mem S [13] (A.take 9) (A.drop 9++[16])
      1 0 0 1 0 8 hS hGS (by decide) (by decide) (by decide) hSr
      (by rw [ha9]; exact hS9) hSeedS hc
    simpa only [ha9,inv,PhaseSixteenTwentyFourHighSevenLateClassification.inv] using hm
  have hAinv : A.take 9∈inv (10::(P.take 9).take 8) a10Four 0 0 4 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
        (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
        (10::P.take 8)++P.drop 8 := by
      rw [h22,List.cons_append,List.take_append_drop]
    have hm := full_padded_prefix_mem A a10Four (10::P.take 8) (P.drop 8)
      0 1 1 0 4 4 hA hGA (by decide) (by decide) (by decide) hAr
      (by simp only [List.length_cons,hp8]; exact hA9) hSeedA hc
    have hMin : min (8:Nat) 9=8 := by decide
    simpa only [List.length_cons,hp8,List.take_take,hMin,
      inv,PhaseSixteenTwentyFourHighSevenLateClassification.inv] using hm
  have hPinv : P.take 9∈inv ys p7336 1 0 1 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
        ys++(V++[4]) := by
      simpa only [List.append_assoc] using h24
    have hm := full_padded_prefix_mem P p7336 ys (V++[4])
      1 1 0 0 1 2 hP hGP (by decide) (by decide) (by decide) hPr
      (by rw [hys9]; exact hP9) hSeedP hc
    simpa only [hys9,inv,PhaseSixteenTwentyFourHighSevenLateClassification.inv] using hm
  have hPrefix := a10_seven_of_memberships
    ys (P.take 9) (A.take 9) (S.take 9) hy hPinv hAinv hSinv
  have hMin : min (7:Nat) 9=7 := by decide
  simpa only [List.take_take,hMin] using hPrefix

theorem returning_head_seven_A10_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (h29 : Q 29=highThreeTargetPrefix++R)
    (h7 : (Q 23).headD 0=7)
    (hA4 : (Q 21).take 4=[7,10,10,10]) :
    LowThreeActualWholeResult Q R ∧
      (Q 21).take 7=[7,10,10,10,6,10,9] := by
  have hPrior : LowThreeActualWholeResult Q R :=
    returning_head_seven_three_low_complete_words Q h R h29 h7
  refine ⟨hPrior,?_⟩
  have hFour := hPrior.1.1
  have hNoEight := hFour.1
  have hEight := hNoEight.1
  have hSix := hEight.1
  have hExcluded := hSix.1
  have hBadParent := hExcluded.1
  have hActual := hBadParent.1
  have hGlobal := hActual.1.1
  have hEarly := hGlobal.1
  have h19 : (Q 19).headD 0=13 := hEarly.2.2.1
  have hEarlier := hEarly.2.1.2.1
  rcases hEarlier with ⟨hGS,_,hA,_,h22word,_,_,hGA,_,_,_⟩
  have h23 := hGlobal.2.1
  rcases h23 with ⟨hP,_,_,_,_,h24word,hGP,_,_⟩
  have hGAraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) := by
    simpa only [h22word] using hGA
  have hGPraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) := by
    simpa only [h24word] using hGP
  have hS : bounded (Q 19) := by
    have hStep := h 19 (by decide)
    intro x hx
    exact hStep.1 x (List.mem_append_left _ hx)
  obtain ⟨d,Vold,_,h25old,hSr,hAr,hPr,h20,h22,h24,_,_⟩ := hActual.2.2.2
  obtain ⟨k,W,Y,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hWords⟩ := hPrior.2
  obtain ⟨ys,V,hy,h25nine⟩ := three_words_nine_prefix (Q 25) (Q 27) W Y hWords
  obtain ⟨e,T,he,hys⟩ := (a10_nine_target_properties ys hy).2
  have h25six : Q 25=[7,12,12,9,5,e]++(T++V) := by
    simpa only [hys,List.append_assoc] using h25nine
  have h24Q : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      Q 25++[4] :=
    h24.trans (congrArg (fun X : List Nat => X++[4]) h25old.symm)
  have h24six : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      ([7,12,12,9,5,e]++(T++V))++[4] :=
    h24Q.trans (congrArg (fun X : List Nat => X++[4]) h25six)
  have h24nine : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
      (ys++V)++[4] :=
    h24Q.trans (congrArg (fun X : List Nat => X++[4]) h25nine)
  have hSeedS := head_thirteen_seed (Q 19) h19
  have hSeedScons : ∃ U, Q 19=13::U := by
    simpa only [List.cons_append,List.nil_append] using hSeedS
  have hSeedA := a10_seed_one (Q 21) hA4
  have hde : ((5:Nat)=5 ∧ e=2) ∨ (5=5 ∧ e=6) ∨ (5=7 ∧ e=7) := by
    rcases he with he|he
    · exact Or.inl ⟨rfl,he⟩
    · exact Or.inr (Or.inl ⟨rfl,he⟩)
  have hRows := complete_phase20_phase22_phase24_high_seven_six_cell_rows
    (Q 19) (Q 21) (Q 23) (T++V) 5 e hS hA hP hGS hGAraw hGPraw
    hSr hAr hPr hSeedScons hSeedA hde h20 h22 h24six
  have hFive : ((Q 23).take 4,(Q 21).take 5)∈highSevenSixRowsFive := by
    simpa only [highSevenSixCorrelatedRows] using hRows.2.2.2
  have hP4 := p7336_of_six_rows (Q 23) (Q 21) hA4 hFive
  exact complete_low_three_A10_forces_A7
    (Q 19) (Q 21) (Q 23) ys V hy hS hA hP hGS hGAraw hGPraw
    hSr hAr hPr hSeedS hP4 hA4
    (by simpa only [Nat.zero_add] using h20) h22 h24nine

#print axioms p7336_of_six_rows
#print axioms three_words_nine_prefix
#print axioms head_thirteen_seed
#print axioms a10_seed_one
#print axioms complete_low_three_A10_forces_A7
#print axioms returning_head_seven_A10_seven
end PhaseTwentyTwentyFourHighSevenA10ActualPrefix
end UniformCapLeftTailDynamics
