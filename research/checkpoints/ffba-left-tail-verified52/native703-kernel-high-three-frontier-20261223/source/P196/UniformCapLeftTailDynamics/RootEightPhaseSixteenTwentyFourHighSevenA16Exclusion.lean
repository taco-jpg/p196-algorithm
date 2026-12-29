import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourBadSevenActualExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenSixCellTerminalRows
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenEighteenThirteenOneEightBounds
import P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenTwentyThirteenOneThreeSixExclusion

/-! Same-word composition of the six-cell finite certificate with the two
symbolic phase16/18/20 obstructions. Every inverse membership comes from
the retained complete map. The exceptional S6 row remains tied to its
first A6 image. No finite evaluator is introduced here.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyFourHighSevenLateClassification
open PhaseSixteenTwentyFourBadSevenActualExclusion
open PhaseTwentyTwentyFourHighSevenPrefix
open PhaseTwentyTwentyFourHighSevenSixCellRows
open PhaseTwentyTwentyFourHighSevenSixCellTerminalRows
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseSixteenEighteenThirteenOneEightBounds
open PhaseEighteenTwentyThirteenOneThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixteenTwentyFourHighSevenA16Exclusion

private theorem six_lengths (s a p v : Nat)
    (h20 : s+1=a+1) (h22 : a+1=p+1)
    (h24 : p+1=(6+v)+1) : 6≤s ∧ 6≤a ∧ 6≤p := by
  omega

private theorem phase20_possible_of_same_inverse
    (a xs : List Nat) (hm : xs∈phase20SixInverse a) :
    phase20ThirteenPossible a=true := by
  apply decide_eq_true
  change xs∈
    prefixPreimages a [13] 1 0 1 0 0 ++
      prefixPreimages a [13] 1 0 1 1 1 at hm
  rcases List.mem_append.mp hm with h0 | h1
  · left
    intro hz
    rw [hz] at h0
    exact List.not_mem_nil h0
  · right
    intro hz
    rw [hz] at h1
    exact List.not_mem_nil h1

private theorem word_of_take (X xs : List Nat) (n : Nat)
    (h : X.take n=xs) : X=xs++X.drop n := by
  have hWord := (List.take_append_drop n X).symm
  rw [h] at hWord
  exact hWord

theorem complete_same_six_prefix_memberships
    (S A P V : List Nat) (e : Nat)
    (hS : bounded S) (hA : bounded A) (hP : bounded P)
    (hGS : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hGA : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hSr : exitCarry S.reverse 0=1)
    (hAr : exitCarry A.reverse 1=0)
    (hPr : exitCarry P.reverse 1=0)
    (hSeedS : ∃ T, S=[13]++T)
    (hSeedA : ∃ T, A=[7]++T)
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
      ([7,12,12,9,5,e]++V)++[4]) :
    P.take 6∈phase24SixPreimages 5 e ∧
      A.take 6∈phase22SevenSixPreimages (P.take 6) ∧
      S.take 6∈phase20SixInverse (A.take 6) := by
  have h20len : S.length+1=A.length+1 := by
    have he := congrArg List.length h20
    simpa only [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using he
  have h22len : A.length+1=P.length+1 := by
    have he := congrArg List.length h22
    simpa only [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_cons] using he
  have h24len : P.length+1=(6+V.length)+1 := by
    have he := congrArg List.length h24
    simpa only [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using he
  obtain ⟨hS6,hA6,hP6⟩ := six_lengths S.length A.length P.length V.length
    h20len h22len h24len
  have hA6len : (A.take 6).length=6 := List.length_take_of_le hA6
  have hP5 : 5≤P.length := Nat.le_trans (by decide : (5:Nat)≤6) hP6
  have hP5len : (P.take 5).length=5 := List.length_take_of_le hP5
  have h20cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
      A.take 6++(A.drop 6++[16]) := by
    rw [h20,←List.append_assoc,List.take_append_drop]
  have hSraw := full_padded_prefix_mem S [13] (A.take 6) (A.drop 6++[16])
    1 0 0 1 0 8 hS hGS (by decide) (by decide) (by decide)
    hSr (by rw [hA6len]; exact hS6) hSeedS h20cut
  have hSmem : S.take 6∈phase20SixInverse (A.take 6) := by
    simpa only [hA6len,inv,phase20SixInverse,Nat.reduceAdd] using hSraw
  have h22cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
      (10::P.take 5)++P.drop 5 := by
    rw [h22,List.cons_append,List.take_append_drop]
  have h22outlen : (10::P.take 5).length≤A.length := by
    simpa only [List.length_cons,hP5len,Nat.reduceAdd] using hA6
  have hAraw := full_padded_prefix_mem A [7] (10::P.take 5) (P.drop 5)
    0 1 1 0 4 4 hA hGA (by decide) (by decide) (by decide)
    hAr h22outlen hSeedA h22cut
  have hMin5 : min (5:Nat) 6=5 := by decide
  have hAmem : A.take 6∈phase22SevenSixPreimages (P.take 6) := by
    apply List.mem_filter.mpr
    refine ⟨?_,phase20_possible_of_same_inverse (A.take 6) (S.take 6) hSmem⟩
    simpa only [inv,List.take_take,hMin5,List.length_cons,hP5len,Nat.reduceAdd]
      using hAraw
  have h24cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
      [7,12,12,9,5,e]++(V++[4]) := by
    simpa only [List.append_assoc] using h24
  have hPraw := full_padded_prefix_mem P [] [7,12,12,9,5,e] (V++[4])
    1 1 0 0 1 2 hP hGP (by decide) (by decide) (by decide)
    hPr (by simpa only [List.length_cons,List.length_nil,Nat.reduceAdd] using hP6)
    ⟨P,by simp only [List.nil_append]⟩ h24cut
  have hPmem : P.take 6∈phase24SixPreimages 5 e := by
    simpa only [inv,phase24SixPreimages,List.length_cons,List.length_nil,Nat.reduceAdd]
      using hPraw
  exact ⟨hPmem,hAmem,hSmem⟩

private theorem phase18_terminal_six_cut (E S : List Nat)
    (hEImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (h18 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
      S++[4]) :
    Terminal16State (S.take 6++(S.drop 6++[4,10])) 3 := by
  have hTerminal : Terminal16State ((S++[4])++[10]) 3 :=
    padded_terminal16_state
      (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) (S++[4]) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0)
      2 3 hEImage (by decide) (by decide) (by decide)
      (by simp only [Nat.add_zero]) h18.symm
  have hWhole : Terminal16State (S++[4,10]) 3 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hTerminal
  simpa only [←List.append_assoc,List.take_append_drop] using hWhole

theorem phase16_twentyfour_high_seven_A16_impossible
    (E S A P V : List Nat) (e : Nat)
    (hE : bounded E)
    (hEImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hEHead : E.headD 0=4 ∨ E.headD 0=9)
    (h16 : Terminal16State (E++[13]) 3)
    (hS : bounded S) (hA : bounded A) (hP : bounded P)
    (hGS : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hGA : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hSr : exitCarry S.reverse 0=1)
    (hAr : exitCarry A.reverse 1=0)
    (hPr : exitCarry P.reverse 1=0)
    (hSeedS : ∃ T, S=[13]++T)
    (hSeedA : ∃ T, A=[7]++T)
    (he : e=2 ∨ e=6)
    (h18 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
      S++[4])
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
      ([7,12,12,9,5,e]++V)++[4])
    (hA4 : A.take 4=[7,10,10,16]) : False := by
  obtain ⟨hPmem,hAmem,hSmem⟩ := complete_same_six_prefix_memberships
    S A P V e hS hA hP hGS hGA hGP hSr hAr hPr hSeedS hSeedA h20 h22 h24
  have hMin4 : min (4:Nat) 6=4 := by decide
  have hA4cut : (A.take 6).take 4=[7,10,10,16] := by
    simpa only [List.take_take,hMin4] using hA4
  have hArows := high_seven_six_A16_rows e (P.take 6) (A.take 6)
    he hPmem hAmem hA4cut
  have hTerminal := phase18_terminal_six_cut E S hEImage h18
  have hSrows := phase20_six_terminal_rows (A.take 6) (S.take 6)
    (S.drop 6++[4,10]) hArows hSmem hTerminal
  rcases hSrows with hS4 | ⟨hA6,hS6⟩
  · have hFour : S.take 4=[13,1,8,9] := by
      simpa only [List.take_take,hMin4] using hS4
    have hSword : S=13::1::8::9::S.drop 4 := by
      simpa only [List.cons_append,List.nil_append] using
        word_of_take S [13,1,8,9] 4 hFour
    have h18four : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
        (13::1::8::9::S.drop 4)++[4] :=
      h18.trans (congrArg (fun X : List Nat => X++[4]) hSword)
    exact phase16_phase18_thirteen_one_eight_low_impossible
      E (S.drop 4) 9 hE hEImage hEHead h16 h18four (by decide)
  · have hSword : S=13::1::3::9::11::13::S.drop 6 := by
      simpa only [sSixException,List.cons_append,List.nil_append] using
        word_of_take S sSixException 6 hS6
    have hAword : A=7::10::10::16::12::11::A.drop 6 := by
      simpa only [a16SixFirst,List.cons_append,List.nil_append] using
        word_of_take A a16SixFirst 6 hA6
    exact phase18_phase20_exceptional_six_impossible
      E S A (S.drop 6) (A.drop 6) hEImage hS hGS hSword hAword h18 h20

#print axioms six_lengths
#print axioms phase20_possible_of_same_inverse
#print axioms word_of_take
#print axioms complete_same_six_prefix_memberships
#print axioms phase18_terminal_six_cut
#print axioms phase16_twentyfour_high_seven_A16_impossible
end PhaseSixteenTwentyFourHighSevenA16Exclusion
end UniformCapLeftTailDynamics
