import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoSevenElevenReverseZero
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenSixSevenElevenActual

/-! SAME actual c7 branch selects following9. The entire previous trace
is retained, and no reverse-zero condition is added as a premise.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelvePreimage PhaseThirtyFiveOnePullback
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtySixThirtyEightTenThirteenSevenSixSevenElevenActual
open PhaseThirtyTwoSevenElevenReverseZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtySixThirtyEightTenThirteenSevenSixSevenNineActual

abbrev SevenSixSevenEarlierNineTrace
    (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenSixSevenEarlierElevenTrace Q W ∧
    (((Q 35).drop 6).headD 0=7 →
      ∃ (C G H : List Nat) (u i : Nat) (L : List Nat),
        bounded C ∧ bounded G ∧ bounded H ∧ bounded L ∧ L≠[] ∧
        ((u=1 ∧ i=0) ∨ (u=10 ∧ i=1)) ∧
        Q 33=12::9::10::18::17::14::7::11::C ∧
        Q 34=5::0::2::18::16::9::16::2::G ∧
        Q 35=7::5::2::11::16::7::7::9::H ∧
        G=N152CarrySeparation.NeutralRunInverse.aligned C 1 1 ∧
        exitCarry C.reverse 1=0 ∧ exitCarry H.reverse 1=1 ∧
        phase32AfterSecond L u i=(10::18::17::14::7::11::C)++[16] ∧
        paddedScan G 0 1 ((2+exitCarry G.reverse 1)%10) 4=H++[10])

theorem phase39_seven_six_earlier_seven_nine_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hWhole : SevenSixSevenEarlierElevenTrace Q W) :
    SevenSixSevenEarlierNineTrace Q W := by
  refine ⟨hWhole,?_⟩
  intro hC7
  obtain ⟨C,G,H,e,u,i,L,hC,hG,hH,hL,hLne,hui,
    h33,h34,h35,hGword,hRows,h32,hTail⟩ := hWhole.2 hC7
  have hCr := (phase32_ten_eighteen_seventeen_fourteen_seven_eleven_reverse_zero
    L C u i hL hC hui h32).2
  have hNine : e=9 ∧ exitCarry H.reverse 1=1 := by
    rcases hRows with h9 | h10
    · exact ⟨h9.1,h9.2.2⟩
    · exact False.elim ((by decide : (0:Nat)≠1) (hCr.symm.trans h10.2))
  obtain ⟨he,hHr⟩ := hNine
  refine ⟨C,G,H,u,i,L,hC,hG,hH,hL,hLne,hui,h33,?_,?_,
    hGword,hCr,hHr,h32,?_⟩
  · simpa only [hCr,Nat.add_zero] using h34
  · simpa only [he] using h35
  · simpa only [hCr,Nat.add_zero] using hTail

theorem phase39_seven_six_actual_seven_nine_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 6 W) :
    SevenSixSevenEarlierNineTrace Q W := by
  exact phase39_seven_six_earlier_seven_nine_sources Q W
    (phase39_seven_six_actual_seven_eleven_sources Q W hKeep)

theorem returning_phase39_seven_six_seven_nine_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::6::W) :
    SevenSixSevenEarlierNineTrace Q W := by
  exact phase39_seven_six_earlier_seven_nine_sources Q W
    (returning_phase39_seven_six_seven_eleven_sources Q h W hPrefix)

#print axioms phase39_seven_six_earlier_seven_nine_sources
#print axioms phase39_seven_six_actual_seven_nine_sources
#print axioms returning_phase39_seven_six_seven_nine_sources

end PhaseThirtySixThirtyEightTenThirteenSevenSixSevenNineActual
end UniformCapLeftTailDynamics
