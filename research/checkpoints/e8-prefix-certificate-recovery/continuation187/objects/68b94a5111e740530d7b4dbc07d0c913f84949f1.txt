import P196.NeutralNineCap.EightBulkEighteenSeventhRefinement
import P196.NeutralNineCap.EightBulkThirteenLateCarry
import P196.NeutralNineCap.EightBulkEighteenLateSixthExclusion

/-! Four correlated branches of the actual phase-nine sixth-eighteen arm.
The SAME positive 304*k return, width at least seven, and complete
phase-nine last-six hypotheses remain explicit. The conditional endpoint
uses the existing Q18 profiles with DoubleNine and late-sixth exclusions.
The second endpoint uses the generic Q13 theorem to discharge the actual
fifth-low12-zero premise. No surviving branch is asserted realizable.
SOURCE_ONLY_UNCOMPILED. All pending providers remain explicit.
-/
namespace NeutralNineCap.EightBulkEighteenFourBranchRefinement

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement
open NeutralNineCap.EightBulkPhaseNineSixthProfile
open NeutralNineCap.EightBulkPhaseNineSeventhProfile
open NeutralNineCap.EightBulkEighteenSeventhRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- Phase-nine seventh coefficient and entering low bit, with the
actual phase-eleven sixth coefficient and entering low bit. -/
def EighteenFourBranchProfile (p ell C s : Nat) : Prop :=
  (p=0 ∧ ell=1 ∧ C=10) ∨
  (p=1 ∧ ell=1 ∧ C=12 ∧ s=1) ∨
  (p=5 ∧ ell=0 ∧ C=10) ∨
  (p=6 ∧ ell=0 ∧ C=12 ∧ s=1)

private theorem four_branch_scalar
    (p ell m v f C s D n : Nat)
    (hell : ell≤1) (hm : m≤1) (hs : s≤1)
    (hearly : EighteenSeventhEarlyProfile p ell m v f C s)
    (hzero : EighteenSeventhZeroNextProfile p ell C s D n)
    (hnine : C=9 → s=1 → n=0 → False)
    (hbad : C=11 ∨ C=13 ∨ C=14 ∨ (C=12 ∧ s=0) → False) :
    EighteenFourBranchProfile p ell C s := by
  rcases hearly with ⟨hp8,hv,hf,hC,hcarry,hC9,hC17,hp4early,hp0early⟩
  rcases hzero with ⟨hC9zero,hC14,hp7,hp3,hp4zero,hp7zero,hp0zero⟩
  have hnot4 : p≠4 := by
    intro hp4
    rcases hp4zero hp4 with ⟨hell1,hCeq,hs1,hD9,hn0⟩
    exact hnine hCeq hs1 hn0
  have hnot00 : ¬ (p=0 ∧ ell=0) := by
    intro hz
    rcases hp0zero hz.1 hz.2 with ⟨hCeq,hs1,hD9,hn0⟩
    exact hnine hCeq hs1 hn0
  have hnot11 : C≠11 := fun h11 => hbad (Or.inl h11)
  have hnot13 : C≠13 := fun h13 => hbad (Or.inr (Or.inl h13))
  have hnot14 : C≠14 := fun h14 => hbad (Or.inr (Or.inr (Or.inl h14)))
  have htwelve : C=12 → s=1 := by
    intro h12
    have hnot0 : s≠0 := fun hs0 =>
      hbad (Or.inr (Or.inr (Or.inr ⟨h12,hs0⟩)))
    omega
  unfold EighteenFourBranchProfile
  omega

/-- Four branches with the actual fifth-low12-zero premise explicit. -/
theorem returning_phase_nine_ten_eighteen_four_branches_of_zero_next
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=18)
    (hzero : fifthLastLowAtTwelveQ18 k R=0) :
    EighteenFourBranchProfile
      (capCell k R 9 7) (seventhLastLowAtNine k R)
      (capCell k R 11 6) (sixthLastLowAtEleven k R) := by
  have hw6 : 6≤(R 0).length := Nat.le_trans (by decide : 6≤7) hw
  rcases returning_phase_nine_ten_eighteen_seventh_early_profile
      k R hk h hw ha hb hc hd hy hq with
    ⟨hl9,hl11,h17,h1,h9,h6a,h6b,h2,h5,early⟩
  have zero := returning_phase_nine_ten_eighteen_seventh_zero_next_restrictions
    k R hk h hw ha hb hc hd hy hq hzero
  have tr := NeutralNineCap.EightBulkLateTerminalBoundary.actual_tail_trace
    k R hk h hw6
  have hell : seventhLastLowAtNine k R≤1 :=
    q18LowBound (q18ActualTrace k R hk h) 9 0
  have hm : seventhLastLowAtTen k R≤1 :=
    q18LowBound (q18ActualTrace k R hk h) 10 0
  have hs : sixthLastLowAtEleven k R≤1 := by
    simpa only [NeutralNineCap.EightBulkLateTerminalBoundary.tailLow,
      sixthLastLowAtEleven,Nat.add_zero] using tr.low_bound 11 0
  have hnext : NeutralNineCap.EightBulkLateTerminalBoundary.tailLow k R 12 1=0 := by
    change lowAt (fullRow k R 12) (rightFrameAt 12).lowIn
      (2+(R 0).length+1)=0
    rw [Nat.add_right_comm 2 (R 0).length 1]
    exact hzero
  have hnine (hC9 : capCell k R 11 6=9)
      (hs1 : sixthLastLowAtEleven k R=1)
      (hn0 : sixthLastLowAtTwelveQ18 k R=0) : False := by
    exact NeutralNineCap.EightBulkDoubleNineLateObstruction.returning_phase_eleven_double_nine_impossible
      k R hk h hw6 hC9 h9 h6a h6b h2 h5 hs1 hn0
  have hbad
      (bad : capCell k R 11 6=11 ∨ capCell k R 11 6=13 ∨
        capCell k R 11 6=14 ∨
        (capCell k R 11 6=12 ∧ sixthLastLowAtEleven k R=0)) : False := by
    exact NeutralNineCap.EightBulkEighteenLateSixthExclusion.returning_phase_eleven_sixth_excluded_values_impossible
      k R hk h hw6 (capCell k R 11 6) rfl h9 h6a h6b h2 h5
      early.2.2.2.2.1 hnext bad
  exact four_branch_scalar
    (capCell k R 9 7) (seventhLastLowAtNine k R) (seventhLastLowAtTen k R)
    (capCell k R 10 7) (sixthLastLowAtTen k R)
    (capCell k R 11 6) (sixthLastLowAtEleven k R)
    (capCell k R 12 6) (sixthLastLowAtTwelveQ18 k R)
    hell hm hs early zero hnine hbad

/-- The generic phase-eleven Q13 endpoint discharges the actual
zero-next premise on this SAME q18 returning trace. -/
theorem returning_phase_nine_ten_eighteen_four_branches
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 7≤(R 0).length)
    (ha : capCell k R 9 4=6) (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10) (hd : capCell k R 9 1=6)
    (hy : capCell k R 9 5=10) (hq : capCell k R 9 6=18) :
    fifthLastLowAtTwelveQ18 k R=0 ∧
    EighteenFourBranchProfile
      (capCell k R 9 7) (seventhLastLowAtNine k R)
      (capCell k R 11 6) (sixthLastLowAtEleven k R) := by
  rcases returning_phase_nine_ten_eighteen_seventh_early_profile
      k R hk h hw ha hb hc hd hy hq with
    ⟨hl9,hl11,h17,h1,h9,h6a,h6b,h2,h5,early⟩
  have hw5 : 5≤(R 0).length := Nat.le_trans (by decide : 5≤7) hw
  have hzero : fifthLastLowAtTwelveQ18 k R=0 :=
    NeutralNineCap.EightBulkThirteenLateCarry.returning_phase_eleven_nine_fifth_low_twelve_zero
      k R hk h hw5 h9 h6a h6b h2 h5 hl11
  exact ⟨hzero,returning_phase_nine_ten_eighteen_four_branches_of_zero_next
    k R hk h hw ha hb hc hd hy hq hzero⟩

#print axioms returning_phase_nine_ten_eighteen_four_branches_of_zero_next
#print axioms returning_phase_nine_ten_eighteen_four_branches
end NeutralNineCap.EightBulkEighteenFourBranchRefinement
