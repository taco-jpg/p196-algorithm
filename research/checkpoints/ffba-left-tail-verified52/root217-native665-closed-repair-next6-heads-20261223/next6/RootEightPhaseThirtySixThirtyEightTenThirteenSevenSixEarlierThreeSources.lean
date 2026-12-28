import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixFollowingSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourSixteenFollowingThreeSevenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoSeventeenNineFollowingUpper

/-! Three earlier rows on the actual next6 source16 trace.
The entire preceding trace, the same phase32 witness, both phase34 cuts,
and the full phase36/38 words are retained.
SOURCE_ONLY_UNCOMPILED: direct suppliers retain their existing qualifications. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelvePreimage PhaseThirtyFiveOnePullback
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtyTwoThirtyFourSmallOpeningActual
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixFollowingSources
open PhaseThirtyFourSixteenSevenAlignedSources
open PhaseThirtyFourSixteenFollowingThreeSevenSources
open PhaseThirtyTwoSeventeenNineFollowingUpper
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierThreeSources

abbrev SevenSixEarlierThreeRows (c t k a v : Nat) : Prop :=
  (c=3 ∧ t=9 ∧ k=0 ∧ a=11 ∧ v=3) ∨
  (c=3 ∧ t=14 ∧ k=9 ∧ a=5 ∧ v=12) ∨
  (c=7 ∧ t=14 ∧ k=9 ∧ a=7 ∧ v=16)

abbrev SevenSixSourceSixteenEarlierThreeTrace
    (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenSixSourceSixteenFollowingTrace Q W ∧
    ∃ (c w t k a v : Nat) (B F E Z D1 A : List Nat)
      (u i : Nat) (L : List Nat),
      bounded B ∧ bounded F ∧ bounded E ∧ bounded Z ∧
      bounded D1 ∧ bounded A ∧ bounded L ∧
      L≠[] ∧ E≠[] ∧ D1≠[] ∧
      ((u=1 ∧ i=0) ∨ (u=10 ∧ i=1)) ∧
      Q 33=12::9::10::18::17::t::a::B ∧
      Q 34=5::0::2::18::16::k::v::F ∧
      Q 35=7::5::2::11::16::7::c::E ∧
      Q 36=14::10::5::3::13::15::w::Z ∧
      Q 37=8::6::6::8::7::10::12::D1 ∧
      Q 38=(12::12::16::15::1::5::A)++[8] ∧
      exitCarry E 0=1 ∧ exitCarry D1.reverse 0=0 ∧ exitCarry D1 1=0 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned E 0 1 ∧
      A=N152CarrySeparation.NeutralRunInverse.aligned D1 1 0 ∧
      ((c=3 ∧ w=6 ∧ exitCarry E.reverse 1=0) ∨
       (c=7 ∧ w=15 ∧ exitCarry E.reverse 1=1)) ∧
      D1++[4]=phase36Scan Z ((w+1)/10) ((w+exitCarry Z.reverse 0)%10) ∧
      W=phase38Scan A 0 ((5+exitCarry A.reverse 0)%10) ∧
      SmallPhase34Actual Q 16 (7::c::E) ∧
      phase32AfterSecond L u i=(10::18::17::t::a::B)++[16] ∧
      phase34AfterCell 2 (18::16::k::v::F)=(11::16::7::c::E)++[10] ∧
      phase34AfterCell 18 (16::k::v::F)=(16::7::c::E)++[10] ∧
      (v::F)=N152CarrySeparation.NeutralRunInverse.aligned (a::B) 1 1 ∧
      SevenSixEarlierThreeRows c t k a v ∧
      ((t=9 ∧ k=0 ∧ exitCarry (a::B).reverse 1=1 ∧
          exitCarry B.reverse 1=0 ∧
          F=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 ∧
          paddedScan (v::F) 0 1 (exitCarry (v::F).reverse 1) 4=(c::E)++[10] ∧
          paddedScan F 0 1 ((v+exitCarry F.reverse 1)%10) 4=E++[10]) ∨
       (t=14 ∧ k=9 ∧ exitCarry (a::B).reverse 1=0 ∧
          exitCarry (v::F).reverse 1=1 ∧ exitCarry B.reverse 1=1 ∧
          F=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
          paddedScan (v::F) 1 1 0 4=(c::E)++[10] ∧
          paddedScan F 1 1 ((v+exitCarry F.reverse 1)%10) 4=E++[10]))

theorem phase39_seven_six_following_earlier_three_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hFollowing : SevenSixSourceSixteenFollowingTrace Q W) :
    SevenSixSourceSixteenEarlierThreeTrace Q W := by
  have hWholeSaved := hFollowing
  obtain ⟨hSaved,c,w,E,Z,D1,A38,hE,hZ,hD1,hA38,hEne,hD1ne,
    h35,h36,h37,h38,hEf,hD1r,hD1f,hZword,hAword,hRows,hMap36,hW,hSmall⟩ :=
      hFollowing
  have hSmallSaved := hSmall
  obtain ⟨u,i,L,S,X,hL,hLne,hui,h33,h34,h35small,
    hS,hSne,hX,hXne,hSf,hSr,hXword,h32,h34first,h34last⟩ := hSmall
  have hc : c=3 ∨ c=7 := by
    rcases hRows with h3 | h7
    · exact Or.inl h3.1
    · exact Or.inr h7.1
  obtain ⟨hMap34,t,k,A,J,hSshape,hXshape,hA,hJ,hJword,hArms⟩ :=
    phase34_sixteen_seven_aligned_sources S X (c::E)
      hS hX hSr hXword h34last
  have hAne : A≠[] := by
    intro hnil
    have hJnil : J=[] := by
      simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hJword
    rcases hArms with ⟨ht,hk,hr,hCut⟩ | ⟨ht,hk,hr,hJr,hCut⟩
    · have hlen := congrArg List.length hCut
      simp only [hJnil,padded_scan_length,List.length_nil,List.length_cons,
        List.length_append] at hlen
      omega
    · have hlen := congrArg List.length hCut
      simp only [hJnil,padded_scan_length,List.length_nil,List.length_cons,
        List.length_append] at hlen
      omega
  rcases hArms with ⟨ht9,hk0,hAr1,hPadLow⟩ |
    ⟨ht14,hk9,hAr0,hJr1,hPadHigh⟩
  · have h32low : phase32AfterSecond L u i=(10::18::17::9::A)++[16] := by
      simpa only [hSshape,ht9] using h32
    have hUpper : A.headD 0≤11 :=
      (phase32_ten_eighteen_seventeen_nine_following_upper
        L A u i hL hAne hui h32low).2
    obtain ⟨hPadSaved,hc3,B,F,hAshape,hJshape,hB,hF,hBr,hFword,hTail⟩ :=
      low_three_seven_source_eleven A J E c
        hA hJ hAr1 hUpper hJword hc hPadLow
    have h33new : Q 33=12::9::10::18::17::t::11::B := by
      simpa only [hSshape,hAshape] using h33
    have h34new : Q 34=5::0::2::18::16::k::3::F := by
      simpa only [hXshape,hJshape] using h34
    have h32new : phase32AfterSecond L u i=(10::18::17::t::11::B)++[16] := by
      simpa only [hSshape,hAshape] using h32
    have h34firstNew :
        phase34AfterCell 2 (18::16::k::3::F)=(11::16::7::c::E)++[10] := by
      simpa only [hXshape,hJshape] using h34first
    have h34lastNew :
        phase34AfterCell 18 (16::k::3::F)=(16::7::c::E)++[10] := by
      simpa only [hXshape,hJshape] using h34last
    have hAligned :
        (3::F)=N152CarrySeparation.NeutralRunInverse.aligned (11::B) 1 1 := by
      simpa only [hAshape,hJshape] using hJword
    have hSourcePort : exitCarry (11::B).reverse 1=1 := by
      simpa only [hAshape] using hAr1
    have hPad : paddedScan (3::F) 0 1 (exitCarry (3::F).reverse 1) 4=
        (c::E)++[10] := by
      simpa only [hJshape] using hPadSaved
    have hEarlierRows : SevenSixEarlierThreeRows c t k 11 3 :=
      Or.inl ⟨hc3,ht9,hk0,rfl,rfl⟩
    exact ⟨hWholeSaved,c,w,t,k,11,3,B,F,E,Z,D1,A38,u,i,L,
      hB,hF,hE,hZ,hD1,hA38,hL,hLne,hEne,hD1ne,hui,
      h33new,h34new,h35,h36,h37,h38,hEf,hD1r,hD1f,hZword,hAword,
      hRows,hMap36,hW,hSmallSaved,h32new,h34firstNew,h34lastNew,hAligned,
      hEarlierRows,Or.inl ⟨ht9,hk0,hSourcePort,hBr,hFword,hPad,hTail⟩⟩
  · obtain ⟨hPadSaved,a,v,B,F,hAshape,hJshape,hB,hF,hBr,hFword,hHighRows,hTail⟩ :=
      high_three_seven_sources A J E c
        hA hJ hAr0 hJr1 hJword hc hPadHigh
    have h33new : Q 33=12::9::10::18::17::t::a::B := by
      simpa only [hSshape,hAshape] using h33
    have h34new : Q 34=5::0::2::18::16::k::v::F := by
      simpa only [hXshape,hJshape] using h34
    have h32new : phase32AfterSecond L u i=(10::18::17::t::a::B)++[16] := by
      simpa only [hSshape,hAshape] using h32
    have h34firstNew :
        phase34AfterCell 2 (18::16::k::v::F)=(11::16::7::c::E)++[10] := by
      simpa only [hXshape,hJshape] using h34first
    have h34lastNew :
        phase34AfterCell 18 (16::k::v::F)=(16::7::c::E)++[10] := by
      simpa only [hXshape,hJshape] using h34last
    have hAligned :
        (v::F)=N152CarrySeparation.NeutralRunInverse.aligned (a::B) 1 1 := by
      simpa only [hAshape,hJshape] using hJword
    have hSourcePort : exitCarry (a::B).reverse 1=0 := by
      simpa only [hAshape] using hAr0
    have hTargetPort : exitCarry (v::F).reverse 1=1 := by
      simpa only [hJshape] using hJr1
    have hPad : paddedScan (v::F) 1 1 0 4=(c::E)++[10] := by
      simpa only [hJshape] using hPadSaved
    have hEarlierRows : SevenSixEarlierThreeRows c t k a v := by
      rcases hHighRows with ⟨hc3,ha5,hv12⟩ | ⟨hc7,ha7,hv16⟩
      · exact Or.inr (Or.inl ⟨hc3,ht14,hk9,ha5,hv12⟩)
      · exact Or.inr (Or.inr ⟨hc7,ht14,hk9,ha7,hv16⟩)
    exact ⟨hWholeSaved,c,w,t,k,a,v,B,F,E,Z,D1,A38,u,i,L,
      hB,hF,hE,hZ,hD1,hA38,hL,hLne,hEne,hD1ne,hui,
      h33new,h34new,h35,h36,h37,h38,hEf,hD1r,hD1f,hZword,hAword,
      hRows,hMap36,hW,hSmallSaved,h32new,h34firstNew,h34lastNew,hAligned,
      hEarlierRows,
      Or.inr ⟨ht14,hk9,hSourcePort,hTargetPort,hBr,hFword,hPad,hTail⟩⟩

theorem phase39_seven_six_actual_earlier_three_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenSixSourceSixteenEarlierThreeTrace Q W := by
  exact phase39_seven_six_following_earlier_three_sources Q W
    (phase39_seven_six_actual_following_sources Q W hKeep)

theorem returning_phase39_seven_six_earlier_three_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::6::W) :
    SevenSixSourceSixteenEarlierThreeTrace Q W := by
  exact phase39_seven_six_following_earlier_three_sources Q W
    (returning_phase39_seven_six_following_sources Q h W hPrefix)

#print axioms phase39_seven_six_following_earlier_three_sources
#print axioms phase39_seven_six_actual_earlier_three_sources
#print axioms returning_phase39_seven_six_earlier_three_sources

end PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierThreeSources
end UniformCapLeftTailDynamics
