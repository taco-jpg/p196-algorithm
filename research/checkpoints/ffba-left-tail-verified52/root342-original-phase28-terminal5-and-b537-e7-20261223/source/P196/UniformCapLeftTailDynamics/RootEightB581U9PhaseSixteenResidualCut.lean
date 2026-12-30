import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact phase16 residual from the original U9 B-tail9,1,10+s.
The following M source carry stays explicit. The complete target and
its literal13 terminal border are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9PhaseSixteenResidualCut

theorem phase16_nine_one_ten_eleven_complete_cut
    (M V : List Nat) (s : Nat) (hs : s≤1)
    (hM : bounded M)
    (hImage : bounded (aligned (9::1::(10+s)::M) 1 1))
    (hV : bounded V)
    (hState : Terminal16State (V++[13]) 9)
    (hMap : V=paddedScan (aligned (9::1::(10+s)::M) 1 1) 0 1 9 4) :
    ∃ N, V=18::13::(4+(2*s+exitCarry M.reverse 1))::N ∧
      bounded N ∧ exitCarry M.reverse 1≤1 ∧
      Terminal16State (N++[13]) (2*s+exitCarry M.reverse 1) ∧
      AlignedPaddedState M N 1 1 1
        (2*s+exitCarry M.reverse 1) 4 (exitCarry M.reverse 1) ∧
      paddedScan (aligned M 1 1) 0 1
        (2*s+exitCarry M.reverse 1+exitCarry (aligned M 1 1).reverse 1) 4=N ∧
      exitCarry ((4+(2*s+exitCarry M.reverse 1))::N).reverse 1=0 := by
  let m := exitCarry M.reverse 1
  have hm : m≤1 := exit_bound M.reverse 1 (by decide)
    (fun a ha => hM a (List.mem_reverse.mp ha))
  let g := 2*s+m
  have hg : g≤3 := by dsimp only [g]; omega
  let H := aligned M 1 1
  let Y := (10+s)::M
  have hYReverse : exitCarry Y.reverse 1=1 := by
    simp only [Y,List.reverse_cons,exit_append,exitCarry]
    change (10+s+m)/10=1
    omega
  have hThirdHead : (10+s+0)%10+(10+s+m)%10=g := by
    dsimp only [g]
    omega
  have hThirdLow : (10+s+0)/10=1 := by omega
  have hYForm : aligned Y 0 1=g::H := by
    rw [show Y=(10+s)::M from rfl,aligned_cons]
    change ((10+s+0)%10+(10+s+m)%10)::
      aligned M ((10+s+0)/10) 1=g::H
    rw [hThirdHead,hThirdLow]
  have hMiddleReverse : exitCarry (1::Y).reverse 1=0 := by
    rw [List.reverse_cons,exit_append,hYReverse] <;> rfl
  have hMiddleForm : aligned (1::Y) 1 1=4::g::H := by
    rw [aligned_cons,hYReverse]
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using congrArg (fun A : List Nat => 4::A) hYForm
  have hForm : aligned (9::1::(10+s)::M) 1 1=9::4::g::H := by
    change aligned (9::1::Y) 1 1=9::4::g::H
    rw [aligned_cons,hMiddleReverse]
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using congrArg (fun A : List Nat => 9::A) hMiddleForm
  have hH : bounded H := fun a ha => hImage a
    (by rw [hForm]; exact List.mem_cons_of_mem 9
      (List.mem_cons_of_mem 4 (List.mem_cons_of_mem g ha)))
  have hHBit : exitCarry H.reverse 1≤1 :=
    exit_bound H.reverse 1 (by decide)
      (fun a ha => hH a (List.mem_reverse.mp ha))
  have hGReverse : exitCarry (g::H).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    omega
  have hFirstPad : (9+exitCarry (4::g::H).reverse 1)%10=9 := by
    rw [List.reverse_cons,exit_append,hGReverse] <;> rfl
  have hSecondPad : (4+exitCarry (g::H).reverse 1)%10=4 := by
    simp only [hGReverse,Nat.reduceAdd,Nat.reduceMod]
  have hThirdTarget : g%10+4=4+g := by omega
  have hThirdForward : g/10=0 := by omega
  have hThirdPad : (g+exitCarry H.reverse 1)%10=
      g+exitCarry H.reverse 1 := by omega
  let N := paddedScan H 0 1 (g+exitCarry H.reverse 1) 4
  have hWord : V=18::13::(4+g)::N := by
    simpa only [hForm,padded_scan_cons,hFirstPad,hSecondPad,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hThirdTarget,
      hThirdForward,hThirdPad,N] using hMap
  have hN : bounded N := fun a ha => hV a
    (by rw [hWord]; exact List.mem_cons_of_mem 18
      (List.mem_cons_of_mem 13 (List.mem_cons_of_mem (4+g) ha)))
  have hNBit : exitCarry N.reverse 1≤1 :=
    exit_bound N.reverse 1 (by decide)
      (fun a ha => hN a (List.mem_reverse.mp ha))
  have hTargetReverse : exitCarry ((4+g)::N).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    omega
  have hStateFirst : Terminal16State (13::(4+g)::(N++[13])) 9 :=
    terminal16_normal_step (13::(4+g)::(N++[13])) 9 18
      (by simpa only [hWord,List.cons_append] using hState) (by decide) (by decide)
  have hStateSecond : Terminal16State ((4+g)::(N++[13])) 4 :=
    terminal16_normal_step ((4+g)::(N++[13])) 9 13 hStateFirst
      (by decide) (by decide)
  have hStateN : Terminal16State (N++[13]) g := by
    have hNext := terminal16_normal_step (N++[13]) 4 (4+g) hStateSecond
      (by omega) (by omega)
    have hDifference : (4+g)-4=g := by omega
    simpa only [hDifference] using hNext
  have hFrame : AlignedPaddedState M N 1 1 1 g 4 m :=
    { source_bounded := hM
      image_bounded := hH
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hm
      scan := ⟨0,g+exitCarry H.reverse 1,by decide,
        by dsimp only [H]; omega,rfl⟩ }
  exact ⟨N,hWord,hN,hm,hStateN,hFrame,rfl,hTargetReverse⟩

#print axioms phase16_nine_one_ten_eleven_complete_cut
end B581U9PhaseSixteenResidualCut
end UniformCapLeftTailDynamics
