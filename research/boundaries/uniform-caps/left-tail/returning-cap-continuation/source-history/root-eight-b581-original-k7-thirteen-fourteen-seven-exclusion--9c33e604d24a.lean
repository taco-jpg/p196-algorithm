import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFourteenPhase49Preimage
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightOriginalK7FifteenEightExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthElevenZeroOnePhysical

/-! The existing original K7 D cut excludes the C14,7 leaf of the SAME
R15/next9 positive history. The phase49 prefix is derived internally
through the retained C14 records; no independent arrival or realization
premise is added. The distinct C14,6 row is not excluded here.
The original K7 record is kept explicitly, without a K3 conversion.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N76UniformCapAccounting
open B581Row107U9SevenFourthElevenZeroOnePhysical
open PhaseSixtyOneThirteenFifteenNineEarlierPositive
open PhaseSixtyOneThirteenFifteenNineEleven
open PhaseSixtyOneThirteenFifteenNineSix
open PhaseSixtyOneThirteenFourteenFollowing
open PhaseSixtyOneThirteenFourteenPhase52
open PhaseSixtyOneThirteenFourteenSevenFollowing
open PhaseSixtyOneThirteenFourteenSevenTen
open PhaseSixtyOneThirteenFourteenSevenTenSourceNine
open PhaseSixtyOneThirteenFourteenPhase49Preimage
open PhaseFortyEightOriginalK7FifteenEightExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581OriginalK7ThirteenFourteenSevenExclusion

theorem fourteen_phase49_original_k7_impossible
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V : List Nat)
    (hReturn : ReturningLeftCap 0 Q)
    (hOriginal : U9SevenFourthElevenZeroOneCutData Q)
    (h : ThirteenFourteenPhase49PreimageData
      Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V) :
    False := by
  have h47 : Q 47=16::11::8::(Q 47).drop 3 := by
    simpa only [List.cons_append,List.nil_append] using hOriginal.word47
  exact returning_phase47_eight_phase49_fifteen_eight_impossible
    Q ((Q 47).drop 3) (5::V) hReturn h47 h.word49

theorem fourteen_seven_original_k7_impossible
    (Q : Nat → List Nat)
    (C D E F K X R A B Z T U A1 B1 N P : List Nat)
    (hOriginal : U9SevenFourthElevenZeroOneCutData Q)
    (h : ThirteenFifteenNineEarlierPositiveData
      Q C D E F K X R A B Z T U A1 B1 N P)
    (hFourteen : C.headD 0=14) (hSeven : C.tail.headD 0=7) :
    False := by
  obtain ⟨E1,hEleven⟩ := phase57_eleven_of_fifteen_nine_earlier_positive
    Q C D E F K X R A B Z T U A1 B1 N P h
  obtain ⟨D1,hSix⟩ := phase55_six_of_fifteen_nine_eleven
    Q C D E F K X R A B Z T U A1 B1 N P E1 hEleven
  obtain ⟨C2,D2,E2,hFourteenData⟩ := phase53_fourteen_following_rows
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 hSix hFourteen
  obtain ⟨Y,h52⟩ := phase51_following_of_fourteen_rows
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 hFourteenData
  have hSevenWord : C=14::7::C2 := by
    rcases h52.rows with hSixRow|hSevenRow
    · have hBad : (6:Nat)=7 := by
        simpa only [hSixRow.1,List.tail_cons,List.headD_cons] using hSeven
      exact False.elim ((by decide : ¬((6:Nat)=7)) hBad)
    · exact hSevenRow.1
  obtain ⟨C3,D3,E3,T1,hFollowing⟩ := phase53_fourteen_seven_following_rows
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y h52 hSevenWord
  have hTen := fourteen_seven_forces_ten
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 hFollowing
  have hNine := fourteen_seven_ten_forces_source_nine
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 hTen
  obtain ⟨V,h49⟩ := fourteen_source_nine_phase49_preimage
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 hNine
  exact fourteen_phase49_original_k7_impossible
    Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C2 D2 E2 Y C3 D3 E3 T1 V
    h.earlier.earlier.phase51.returning hOriginal h49

theorem original_d_fourteen_seven_impossible
    (Q : Nat → List Nat) (B0 X3 : List Nat)
    (C D E F K X R A B Z T U A1 B1 N P : List Nat)
    (hOriginal : U9SevenFourthElevenZeroOneOriginalData Q B0)
    (hThree : Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X3)
    (hFourth : ((Q 43).drop 3).headD 0=11)
    (h45 : exitCarry ((Q 45).drop 4).reverse 1=0)
    (h47 : exitCarry ((Q 47).drop 3).reverse 1=1)
    (h : ThirteenFifteenNineEarlierPositiveData
      Q C D E F K X R A B Z T U A1 B1 N P)
    (hFourteen : C.headD 0=14) (hSeven : C.tail.headD 0=7) :
    False := by
  exact fourteen_seven_original_k7_impossible
    Q C D E F K X R A B Z T U A1 B1 N P
    (hOriginal.late X3 hThree hFourth h45 h47) h hFourteen hSeven

#print axioms fourteen_phase49_original_k7_impossible
#print axioms fourteen_seven_original_k7_impossible
#print axioms original_d_fourteen_seven_impossible
end B581OriginalK7ThirteenFourteenSevenExclusion
end UniformCapLeftTailDynamics
