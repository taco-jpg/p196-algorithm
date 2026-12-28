import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoThirtyFourSevenSixSevenElevenSources

/-! Actual c7 branch retains its entire earlier trace while selecting
source11 and correlated following9/10. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelvePreimage PhaseThirtyFiveOnePullback
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixEarlierThreeSources
open PhaseThirtyTwoSeventeenFourteenSevenUpper
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open PhaseThirtyTwoThirtyFourSevenSixSevenElevenSources
namespace PhaseThirtySixThirtyEightTenThirteenSevenSixSevenElevenActual

abbrev SevenSixSevenEarlierElevenTrace
    (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenSixSourceSixteenEarlierThreeTrace Q W ∧
    (((Q 35).drop 6).headD 0=7 →
      ∃ (C G H : List Nat) (e u i : Nat) (L : List Nat),
        bounded C ∧ bounded G ∧ bounded H ∧ bounded L ∧ L≠[] ∧
        ((u=1 ∧ i=0) ∨ (u=10 ∧ i=1)) ∧
        Q 33=12::9::10::18::17::14::7::11::C ∧
        Q 34=5::0::2::18::16::9::16::(2+exitCarry C.reverse 1)::G ∧
        Q 35=7::5::2::11::16::7::7::e::H ∧
        G=N152CarrySeparation.NeutralRunInverse.aligned C 1 1 ∧
        ((e=9 ∧ exitCarry C.reverse 1=0 ∧ exitCarry H.reverse 1=1) ∨
         (e=10 ∧ exitCarry C.reverse 1=1)) ∧
        phase32AfterSecond L u i=(10::18::17::14::7::11::C)++[16] ∧
        paddedScan G 0 1 ((2+exitCarry C.reverse 1+exitCarry G.reverse 1)%10) 4=
          H++[10])

theorem phase39_seven_six_earlier_seven_eleven_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hWhole : SevenSixSourceSixteenEarlierThreeTrace Q W) :
    SevenSixSevenEarlierElevenTrace Q W := by
  refine ⟨hWhole,?_⟩
  intro hC7
  obtain ⟨hSaved,c,w,t,k,a,v,B,F,E,Z,D1,A,u,i,L,
    hB,hF,hE,hZ,hD1,hA,hL,hLne,hEne,hD1ne,hui,
    h33,h34,h35,h36,h37,h38,hEf,hD1r,hD1f,hZword,hAword,
    hCurrent,h36map,hW,hSmall,h32,h34a,h34b,hEarlierAligned,hEarlierRows,hArms⟩ := hWhole
  have hc : c=7 := by
    rw [h35] at hC7
    change c=7 at hC7
    exact hC7
  have hSelected : t=14 ∧ k=9 ∧ a=7 ∧ v=16 := by
    rcases hEarlierRows with hLow | hMid | hHigh
    · exact False.elim ((by decide : (3:Nat)≠7) (hLow.1.symm.trans hc))
    · exact False.elim ((by decide : (3:Nat)≠7) (hMid.1.symm.trans hc))
    · exact hHigh.2
  obtain ⟨ht,hk,ha,hv⟩ := hSelected
  have hEr : exitCarry E.reverse 1=1 := by
    rcases hCurrent with h3 | h7
    · exact False.elim ((by decide : (3:Nat)≠7) (h3.1.symm.trans hc))
    · exact h7.2.2
  have hHigh : exitCarry B.reverse 1=1 ∧
      F=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
      paddedScan F 1 1 ((16+exitCarry F.reverse 1)%10) 4=E++[10] := by
    rcases hArms with hLow | hHigh
    · exact False.elim ((by decide : (9:Nat)≠14) (hLow.1.symm.trans ht))
    · obtain ⟨ht14,hk9,hAr0,hJr1,hBr,hFword,hPadOld,hPad⟩ := hHigh
      exact ⟨hBr,hFword,by simpa only [hv] using hPad⟩
  obtain ⟨hBr,hFword,hPad⟩ := hHigh
  have hBne : B≠[] := by
    intro hnil
    have hFempty : F=[] := by
      simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left] using hFword
    have hLen := congrArg List.length hPad
    have hAdd : 0+1=E.length+1 := by
      simpa only [hFempty,padded_scan_length,List.length_nil,
        List.length_append,List.length_cons,Nat.add_zero] using hLen
    have hZero : E.length=0 := (Nat.add_right_cancel hAdd).symm
    exact hEne (List.length_eq_zero.mp hZero)
  have h32seven : phase32AfterSecond L u i=(10::18::17::14::7::B)++[16] := by
    simpa only [ht,ha] using h32
  have hUpper := (phase32_ten_eighteen_seventeen_fourteen_seven_following_upper
    L B u i hL hBne hui h32seven).2
  obtain ⟨hPadSaved,C,G,H,e,hBword,hFshape,hEword,hC,hG,hH,hGword,hRows,hTail⟩ :=
    seven_residual_source_eleven B F E hB hF hE hEne hBr hEr hUpper hFword hPad
  refine ⟨C,G,H,e,u,i,L,hC,hG,hH,hL,hLne,hui,?_,?_,?_,hGword,hRows,?_,hTail⟩
  · simpa only [ht,ha,hBword] using h33
  · simpa only [hk,hv,hFshape] using h34
  · simpa only [hc,hEword] using h35
  · simpa only [hBword] using h32seven

theorem phase39_seven_six_actual_seven_eleven_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenSixSevenEarlierElevenTrace Q W := by
  exact phase39_seven_six_earlier_seven_eleven_sources Q W
    (phase39_seven_six_actual_earlier_three_sources Q W hKeep)

theorem returning_phase39_seven_six_seven_eleven_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::6::W) :
    SevenSixSevenEarlierElevenTrace Q W := by
  exact phase39_seven_six_earlier_seven_eleven_sources Q W
    (returning_phase39_seven_six_earlier_three_sources Q h W hPrefix)

#print axioms phase39_seven_six_earlier_seven_eleven_sources
#print axioms phase39_seven_six_actual_seven_eleven_sources
#print axioms returning_phase39_seven_six_seven_eleven_sources

end PhaseThirtySixThirtyEightTenThirteenSevenSixSevenElevenActual
end UniformCapLeftTailDynamics
