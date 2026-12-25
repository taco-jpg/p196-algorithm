import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenLatePrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseEightReverseHead
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenFourteenPhysical

/-! The SAME sixth-eighteen prefix through phase12, including the new
physical reverse guard and the shared phase8 lower bound on its head. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningSixthInternal OpeningThirdInternal OpeningSixthContinuationInternal
open ClosingSixEighteenRelay PhaseEightSixteenPrefix PhaseTenFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ClosingSixEighteenRelay
def TwelveLatePrefix (Q : Nat → List Nat) (E : List Nat) : Prop :=
  NineTenLatePrefix Q E ∧
  ∃ T : List Nat, zeroPrefix (aligned E 1 1)=8::T ∧ bounded T ∧
    exitCarry T 0=0 ∧ exitCarry T.reverse 0=1 ∧ T≠[] ∧ 10≤T.headD 0 ∧
    let W := aligned T 0 0
    let L := phase8Prefix W 4
    let R := aligned L 1 1
    let S := phase10Prefix R 5
    Q 8=W++[4,8,8] ∧ bounded W ∧ Q 9=L++[12,16] ∧ bounded L ∧
    exitCarry L 1=0 ∧ exitCarry L.reverse 1=1 ∧
    Q 10=R++[5,14] ∧ bounded R ∧ Q 11=S++[10] ∧ bounded S ∧
    exitCarry S.reverse 1=1 ∧ Q 12=aligned S 1 1++[1+exitCarry S 1]
end ClosingSixEighteenRelay

theorem returning_left_root_eight_fifth_six_eighteen_twelve_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hroot : Q 0=P++[18,6,0,8,6,2]) :
    TwelveLatePrefix Q (eighteenthFifthPrefix P) := by
  let E := eighteenthFifthPrefix P
  have hlate := returning_left_root_eight_fifth_six_eighteen_late_prefix
    Q h P hroot
  change NineTenLatePrefix Q E at hlate
  have hr := hlate
  dsimp only [NineTenLatePrefix] at hr
  obtain ⟨_,T,hK,hTb,hT0,hTr,hrow8,hWb,hrow9,hLb,hL0,hLr,hrow10⟩ := hr
  have hhead := phase8_reverse_one_head_at_least_ten
    T 4 hTb hTr hWb hLb hLr
  have hnext := returning_phase10_five_or_fourteen_prefix
    Q h (aligned (phase8Prefix (aligned T 0 0) 4) 1 1) 5
    (Or.inl rfl) hrow10
  dsimp only at hnext
  exact ⟨hlate,T,hK,hTb,hT0,hTr,hhead.1,hhead.2,
    hrow8,hWb,hrow9,hLb,hL0,hLr,hrow10,
    hnext.1,hnext.2.1,hnext.2.2.1,hnext.2.2.2.1,hnext.2.2.2.2⟩

theorem checked_left_root_eight_fifth_six_eighteen_twelve_prefix
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (hroot : rowFn rows 0=P++[18,6,0,8,6,2]) :
    TwelveLatePrefix (rowFn rows) (eighteenthFifthPrefix P) :=
  returning_left_root_eight_fifth_six_eighteen_twelve_prefix
    (rowFn rows) (returning_left_of_checked 0 rows h) P hroot

#print axioms returning_left_root_eight_fifth_six_eighteen_twelve_prefix
#print axioms checked_left_root_eight_fifth_six_eighteen_twelve_prefix
end UniformCapLeftTailDynamics
