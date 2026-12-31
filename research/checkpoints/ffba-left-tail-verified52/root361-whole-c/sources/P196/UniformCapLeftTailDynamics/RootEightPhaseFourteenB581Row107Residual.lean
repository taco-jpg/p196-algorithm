import P196.UniformCapLeftTailDynamics.RootEightB537Q11PositiveResidualSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenCommonSixTerminalCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenEighteenB581ForwardSources

/-! The conditional original B581/Q13-row107 phase14 seam.
The complete map determines both actual residual reverse0 exits.
The shared head scalar is reused unchanged through its exact private owner.
All residual words are supplied words; no finite cover or B581 exclusion
is asserted. No inverse or terminal checker is evaluated.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFourteenB581Row107Residual

macro "row107_positive_head_scalar" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightB537Q11PositiveResidualSources
    `UniformCapLeftTailDynamics.B537Q11PositiveResidualSources.b537_positive_head_scalar))

def row107Image (r : Nat) : List Nat := [4,15,1,2,7,12,14,17,4,8+r]

theorem row107_fixed_aligned (r : Nat) (hr : r<=1) :
    N152CarrySeparation.NeutralRunInverse.aligned q13B581Row107 0 r=
      row107Image r := by
  have hBits : r=0 ∨ r=1 := by omega
  rcases hBits with rfl | rfl <;> rfl

theorem row107_fixed_phase14_complete
    (H : List Nat) (r : Nat) (hr : r<=1)
    (hH : exitCarry H.reverse 0<=1) :
    paddedScan (row107Image r++H) 0 0
      (7+exitCarry (row107Image r++H).reverse 0) 8=
      [11,10,7,3,9,10,8,13,12,12+r+(8+r+exitCarry H.reverse 0)/10]++
        paddedScan H 0 0 ((8+r+exitCarry H.reverse 0)%10) 8 := by
  have hRBits : r=0 ∨ r=1 := by omega
  have hHBits : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
  rcases hRBits with rfl | rfl <;> rcases hHBits with hs | hs <;>
    simp only [row107Image,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem b581_row107_phase14_same_residual
    (R W : List Nat) (hR : bounded R)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 0))
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (q13B581Row107++R) 0 0) 0 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (q13B581Row107++R) 0 0).reverse 0) 8=
      ((11::b581Prefix)++W)++[16]) :
    exitCarry R.reverse 0=1 ∧
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned R 0 0).reverse 0=1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R 0 0)
        0 0 0 8=W++[16] := by
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 0 0
  let r := exitCarry R.reverse 0
  let s := exitCarry H.reverse 0
  have hr : r<=1 :=
    exit_bound R.reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hs : s<=1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  have hForward : exitCarry q13B581Row107 0=0 := by rfl
  have hImageSplit :
      N152CarrySeparation.NeutralRunInverse.aligned (q13B581Row107++R) 0 0=
        row107Image r++H := by
    rw [aligned_append,hForward,row107_fixed_aligned r hr]
  have hMapImage :
      paddedScan (row107Image r++H) 0 0
        (7+exitCarry (row107Image r++H).reverse 0) 8=
        ((11::b581Prefix)++W)++[16] := by
    simpa only [hImageSplit] using hMap
  have hNormalized := row107_fixed_phase14_complete H r hr hs
  rw [hMapImage] at hNormalized
  have hCell := congrArg (fun X : List Nat => (X.drop 9).headD 0) hNormalized
  have hLast : 14=12+r+(8+r+s)/10 := by
    simpa only [b581Prefix,List.cons_append,List.nil_append,List.drop,
      List.headD_cons,s] using hCell
  have hrOne : r=1 := by omega
  have hsOne : s=1 := by omega
  have hExitOne : exitCarry H.reverse 0=1 := hsOne
  have hCut := congrArg (fun X : List Nat => X.drop 10) hNormalized
  have hResidual : W++[16]=paddedScan H 0 0 0 8 := by
    simpa only [b581Prefix,List.cons_append,List.nil_append,List.drop,
      hrOne,hExitOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
  exact ⟨hrOne,hsOne,hResidual.symm⟩

theorem row107_state_three_source_image_nine
    (R : List Nat) (hR : bounded R)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 0))
    (hState : Terminal16State (R++[4,10]) 3)
    (hSource : exitCarry R.reverse 0=1)
    (hImage : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned R 0 0).reverse 0=1) :
    R=9::R.tail ∧ exitCarry R.tail.reverse 0=1 ∧
      N152CarrySeparation.NeutralRunInverse.aligned R 0 0=
        9::N152CarrySeparation.NeutralRunInverse.aligned R.tail 0 0 ∧
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned R.tail 0 0).reverse 0=1 ∧
      Terminal16State (R.tail++[4,10]) 6 := by
  cases R with
  | nil =>
    change (0 : Nat)=1 at hSource
    cases hSource
  | cons x R =>
    have hTail : bounded R := fun a ha =>
      hR a (List.mem_cons.mpr (Or.inr ha))
    have hx : x<=13 := by
      have hb := (terminal16_head_bounds ((x::R)++[4,10]) 3 hState).2
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hb
    let s := exitCarry R.reverse 0
    let g := x%10+(x+s)%10
    let H := N152CarrySeparation.NeutralRunInverse.aligned R (x/10) 0
    have hs : s<=1 :=
      exit_bound R.reverse 0 (by decide)
        (fun a ha => hTail a (List.mem_reverse.mp ha))
    have hForm :
        N152CarrySeparation.NeutralRunInverse.aligned (x::R) 0 0=g::H := by
      simpa only [Nat.add_zero,g,H,s] using
        (N152CarrySeparation.NeutralRunInverse.aligned_cons x R 0 0)
    have hBoundH : bounded H := by
      intro a ha
      apply hH a
      rw [hForm]
      exact List.mem_cons.mpr (Or.inr ha)
    have hu : exitCarry H.reverse 0<=1 :=
      exit_bound H.reverse 0 (by decide)
        (fun a ha => hBoundH a (List.mem_reverse.mp ha))
    have hSourceCell : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
    have hImageCell : (g+exitCarry H.reverse 0)/10=1 := by
      simpa only [hForm,List.reverse_cons,exit_append,exitCarry] using hImage
    obtain ⟨hxNine,hsOne,hgNine,huOne⟩ := row107_positive_head_scalar
      x s g (exitCarry H.reverse 0) hx hs hu hSourceCell rfl hImageCell
    have hTailSource : exitCarry R.reverse 0=1 := hsOne
    have hTailImage :
        exitCarry (N152CarrySeparation.NeutralRunInverse.aligned R 0 0).reverse 0=1 := by
      simpa only [H,hxNine,Nat.reduceDiv] using huOne
    have hAligned :
        N152CarrySeparation.NeutralRunInverse.aligned (x::R) 0 0=
          9::N152CarrySeparation.NeutralRunInverse.aligned R 0 0 := by
      simpa only [hgNine,H,hxNine,Nat.reduceDiv] using hForm
    have hStateNine : Terminal16State (9::(R++[4,10])) 3 := by
      simpa only [hxNine,List.cons_append] using hState
    have hStateSix : Terminal16State (R++[4,10]) 6 :=
      terminal16_normal_step (R++[4,10]) 3 9 hStateNine (by decide) (by decide)
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [List.tail_cons,hxNine]
    · simpa only [List.tail_cons] using hTailSource
    · simpa only [List.tail_cons] using hAligned
    · simpa only [List.tail_cons] using hTailImage
    · simpa only [List.tail_cons] using hStateSix

theorem row107_zero_pad_same_target_nine
    (R W : List Nat)
    (hImage : N152CarrySeparation.NeutralRunInverse.aligned R 0 0=
      9::N152CarrySeparation.NeutralRunInverse.aligned R.tail 0 0)
    (hTailImage : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned R.tail 0 0).reverse 0=1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned R 0 0) 0 0 0 8=W++[16])
    (hTargetReverse : exitCarry W.reverse 1=0) :
    W=9::W.tail ∧ exitCarry W.tail.reverse 1=0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R.tail 0 0)
        0 0 0 8=W.tail++[16] := by
  have hCons :
      9::paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R.tail 0 0)
        0 0 0 8=W++[16] := by
    simpa only [hImage,padded_scan_cons,hTailImage,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hMap
  cases W with
  | nil =>
    have hHead := congrArg (fun X : List Nat => X.headD 0) hCons
    have hBad : (9 : Nat)=16 := by
      simpa only [List.nil_append,List.headD_cons] using hHead
    omega
  | cons w W =>
    have hHead := congrArg (fun X : List Nat => X.headD 0) hCons
    have hNine : 9=w := by
      simpa only [List.cons_append,List.headD_cons] using hHead
    have hCut := congrArg List.tail hCons
    have hTailMap :
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R.tail 0 0)
          0 0 0 8=W++[16] := by
      simpa only [List.cons_append,List.tail_cons] using hCut
    have hTargetCell : (9+exitCarry W.reverse 1)/10=0 := by
      simpa only [←hNine,List.reverse_cons,exit_append,exitCarry] using hTargetReverse
    have hTailReverse : exitCarry W.reverse 1=0 := by omega
    refine ⟨?_,?_,?_⟩
    · simpa only [List.tail_cons,hNine]
    · simpa only [List.tail_cons] using hTailReverse
    · simpa only [List.tail_cons] using hTailMap

#print axioms row107_fixed_aligned
#print axioms row107_fixed_phase14_complete
#print axioms b581_row107_phase14_same_residual
#print axioms row107_state_three_source_image_nine
#print axioms row107_zero_pad_same_target_nine
end PhaseFourteenB581Row107Residual
end UniformCapLeftTailDynamics
