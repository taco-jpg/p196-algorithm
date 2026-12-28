import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
import Lean.PrivateName

/-! Shared exact earlier bounds for the remaining actual u10/u15 branches.
The complete phase36 terminal4 is retained. Source review and native
verification are pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEighteenPrefix
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
namespace PhaseThirtySixPrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "prefix36_normal_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_normal_step))
macro "prefix36_head_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion.phase36_scan_head_upper))

theorem phase36_eight_six_one_head_bound
    (U A : List Nat) (j : Nat) (hU : bounded U)
    (hmap : phase18Prefix U=(8::6::1::j::A)++[4]) : j≤10 := by
  have hscan : phase36Scan U 0 (3+exitCarry U.reverse 0)=
      8::6::1::j::(A++[4]) := by
    simpa only [phase18Prefix,phase36Scan,List.cons_append] using hmap
  obtain ⟨a,R,hUword,hR,hi,hcut,hstate⟩ :=
    prefix36_normal_step U (6::1::j::(A++[4])) 0 (3+exitCarry U.reverse 0)
      3 8 hU (by decide) (by intro hn; cases hn)
      (by simp only [Nat.add_zero]) (by decide) (by decide) hscan
  obtain ⟨b,S,hRword,hS,hj,hcut2,hstate2⟩ :=
    prefix36_normal_step R (1::j::(A++[4])) ((a+0)/10)
      ((a+exitCarry R.reverse 0)%10) 5 6 hR hi
      (by intro hn; cases hn) hstate (by decide) (by decide) hcut.symm
  obtain ⟨c,T,hSword,hT,hk,hcut3,hstate3⟩ :=
    prefix36_normal_step S (j::(A++[4])) ((b+(a+0)/10)/10)
      ((b+exitCarry S.reverse 0)%10) 1 1 hS hj
      (by intro hn; cases hn) hstate2 (by decide) (by decide) hcut2.symm
  have hu := prefix36_head_upper T ((c+(b+(a+0)/10)/10)/10)
    ((c+exitCarry T.reverse 0)%10) 0 hT hstate3
  simpa only [←hcut3,List.headD_cons,Nat.zero_add] using hu

theorem phase36_eight_six_six_four_head_bound
    (U A : List Nat) (j : Nat) (hU : bounded U)
    (hmap : phase18Prefix U=(8::6::6::4::j::A)++[4]) : 9≤j := by
  have hscan : phase36Scan U 0 (3+exitCarry U.reverse 0)=
      8::6::6::4::j::(A++[4]) := by
    simpa only [phase18Prefix,phase36Scan,List.cons_append] using hmap
  obtain ⟨a,R,hUword,hR,hi,hcut,hstate⟩ :=
    prefix36_normal_step U (6::6::4::j::(A++[4])) 0 (3+exitCarry U.reverse 0)
      3 8 hU (by decide) (by intro hn; cases hn)
      (by simp only [Nat.add_zero]) (by decide) (by decide) hscan
  obtain ⟨b,S,hRword,hS,hj,hcut2,hstate2⟩ :=
    prefix36_normal_step R (6::4::j::(A++[4])) ((a+0)/10)
      ((a+exitCarry R.reverse 0)%10) 5 6 hR hi
      (by intro hn; cases hn) hstate (by decide) (by decide) hcut.symm
  obtain ⟨c,T,hSword,hT,hk,hcut3,hstate3⟩ :=
    prefix36_normal_step S (4::j::(A++[4])) ((b+(a+0)/10)/10)
      ((b+exitCarry S.reverse 0)%10) 1 6 hS hj
      (by intro hn; cases hn) hstate2 (by decide) (by decide) hcut2.symm
  have hl := phase36_scan_four_following_lower T (j::(A++[4]))
    ((c+(b+(a+0)/10)/10)/10) ((c+exitCarry T.reverse 0)%10) hT hk
    (by intro hn; cases hn) hstate3 hcut3.symm
  simpa only [List.headD_cons] using hl

#print axioms phase36_eight_six_one_head_bound
#print axioms phase36_eight_six_six_four_head_bound
end PhaseThirtySixPrefixBounds
end UniformCapLeftTailDynamics
