import P196.UniformCapLeftTailDynamics.RootEightClosingSeventeenEighteenLatePrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseEightReverseHead
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelvePorts

/-! The original sixth-seventeen/seventh-eighteen branch through phase12.
All earlier words and the actual forward/reverse ports remain correlated. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningSixthInternal OpeningThirdInternal OpeningSixthContinuationInternal
open ClosingSeventeenRelay PhaseEightSixteenPrefix PhaseTenFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ClosingSeventeenRelay
def FifteenTenTwelvePrefix (Q : Nat → List Nat) (E : List Nat) : Prop :=
  FifteenTenLatePrefix Q E ∧
  ∃ T : List Nat,
    elevenPrefix (N152CarrySeparation.NeutralRunInverse.aligned E 1 1)=8::T ∧
    bounded T ∧ exitCarry T 0=0 ∧ exitCarry T.reverse 0=1 ∧
    T≠[] ∧ 10≤T.headD 0 ∧
    let W := N152CarrySeparation.NeutralRunInverse.aligned T 0 0
    let L := phase8Prefix W 8
    let R := N152CarrySeparation.NeutralRunInverse.aligned L 1 1
    let S := phase10Prefix R 14
    Q 8=W++[8,8,8] ∧ bounded W ∧ Q 9=L++[16,16] ∧ bounded L ∧
    exitCarry L 1=1 ∧ exitCarry L.reverse 1=1 ∧
    Q 10=R++[14,14] ∧ bounded R ∧ Q 11=S++[10] ∧ bounded S ∧
    exitCarry S 1=1 ∧ exitCarry S.reverse 1=1 ∧
    Q 12=N152CarrySeparation.NeutralRunInverse.aligned S 1 1++[2]
end ClosingSeventeenRelay

theorem returning_left_root_eight_fifth_six_seventeen_eighteen_twelve_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hroot : Q 0=P++[18,17,6,0,8,6,2]) :
    FifteenTenTwelvePrefix Q (eighteenthFifthPrefix P) := by
  let E := eighteenthFifthPrefix P
  have hlate := returning_left_root_eight_fifth_six_seventeen_eighteen_late_prefix
    Q h P hroot
  change FifteenTenLatePrefix Q E at hlate
  have hr := hlate
  dsimp only [FifteenTenLatePrefix] at hr
  obtain ⟨_,_,_,_,T,hK,hTb,hTr,hT0,hrow8,hWb,hrow9,hLb,hL1,hLr,hrow10⟩ := hr
  have hhead := phase8_reverse_one_head_at_least_ten
    T 8 hTb hTr hWb hLb hLr
  have hnext := returning_phase10_five_or_fourteen_twelve_ports
    Q h (N152CarrySeparation.NeutralRunInverse.aligned
      (phase8Prefix (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 8) 1 1)
    14 (Or.inr rfl) hrow10
  dsimp only at hnext
  exact ⟨hlate,T,hK,hTb,hT0,hTr,hhead.1,hhead.2,
    hrow8,hWb,hrow9,hLb,hL1,hLr,hrow10,
    hnext.1,hnext.2.1,hnext.2.2.1,hnext.2.2.2.1,
    hnext.2.2.2.2.1,hnext.2.2.2.2.2⟩

theorem checked_left_root_eight_fifth_six_seventeen_eighteen_twelve_prefix
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (hroot : rowFn rows 0=P++[18,17,6,0,8,6,2]) :
    FifteenTenTwelvePrefix (rowFn rows) (eighteenthFifthPrefix P) :=
  returning_left_root_eight_fifth_six_seventeen_eighteen_twelve_prefix
    (rowFn rows) (returning_left_of_checked 0 rows h) P hroot

#print axioms returning_left_root_eight_fifth_six_seventeen_eighteen_twelve_prefix
#print axioms checked_left_root_eight_fifth_six_seventeen_eighteen_twelve_prefix
end UniformCapLeftTailDynamics
