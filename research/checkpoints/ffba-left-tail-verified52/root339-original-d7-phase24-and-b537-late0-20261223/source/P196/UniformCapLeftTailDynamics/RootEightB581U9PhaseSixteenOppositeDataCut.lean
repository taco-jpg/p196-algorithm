import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenB581ResidualOppositeCarries
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseSixteenResidualCut

/-! Consume the unchanged original B581 opposite-port record at its
canonical drop9 cut. The zero image port is supplied by the SAME
phase12/14 transport. No whole-Q/B/n adapter or new prefix evaluator.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseSixteenEighteenB581ForwardSources PhaseSixteenB581ResidualOppositeCarries
open B581U9PhaseSixteenResidualCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9PhaseSixteenOppositeDataCut

theorem b581_u9_phase16_opposite_complete_cut
    (B E S M : List Nat) (s : Nat) (hs : s≤1)
    (hM : bounded M) (hE : bounded E)
    (hImage : bounded (aligned (B.drop 9) 1 1))
    (hData : B581PhaseSixteenOppositeData B E S)
    (hBWord : B.drop 9=9::1::(10+s)::M)
    (hZero : exitCarry (aligned (B.drop 9) 1 1).reverse 1=0) :
    exitCarry (E.drop 9).reverse 1=1 ∧
      ∃ N, E.drop 9=18::13::(4+(2*s+exitCarry M.reverse 1))::N ∧
        E.drop 11=(4+(2*s+exitCarry M.reverse 1))::N ∧
        bounded N ∧ exitCarry M.reverse 1≤1 ∧
        Terminal16State (N++[13]) (2*s+exitCarry M.reverse 1) ∧
        AlignedPaddedState M N 1 1 1
          (2*s+exitCarry M.reverse 1) 4 (exitCarry M.reverse 1) ∧
        paddedScan (aligned M 1 1) 0 1
          (2*s+exitCarry M.reverse 1+exitCarry (aligned M 1 1).reverse 1) 4=N ∧
        exitCarry (E.drop 11).reverse 1=0 := by
  have hOpposite := hData.opposite_residual_carries
  have hEPort : exitCarry (E.drop 9).reverse 1=1 := by
    rw [hZero] at hOpposite
    omega
  have hPrefix : E.take 9=b581EPrefix 0 := by
    simpa only [hZero] using hData.earlier.phase17_prefix
  have hEWord : E=b581EPrefix 0++E.drop 9 := by
    calc
      E=E.take 9++E.drop 9 := (List.take_append_drop 9 E).symm
      _=b581EPrefix 0++E.drop 9 :=
        congrArg (fun A : List Nat => A++E.drop 9) hPrefix
  have hStateWord : Terminal16State ((b581EPrefix 0++E.drop 9)++[13]) 3 :=
    Eq.mp (congrArg (fun A : List Nat => Terminal16State (A++[13]) 3) hEWord)
      hData.earlier.phase17_terminal
  have h0 : Terminal16State
      (4::7::13::16::9::9::16::13::15::(E.drop 9++[13])) 3 := by
    simpa only [b581EPrefix,Nat.reduceAdd,List.append_assoc,
      List.cons_append,List.nil_append] using hStateWord
  have h1 : Terminal16State
      (7::13::16::9::9::16::13::15::(E.drop 9++[13])) 1 :=
    terminal16_normal_step _ 3 4 h0 (by decide) (by decide)
  have h2 : Terminal16State
      (13::16::9::9::16::13::15::(E.drop 9++[13])) 6 :=
    terminal16_normal_step _ 1 7 h1 (by decide) (by decide)
  have h3 : Terminal16State
      (16::9::9::16::13::15::(E.drop 9++[13])) 7 :=
    terminal16_normal_step _ 6 13 h2 (by decide) (by decide)
  have h4 : Terminal16State
      (9::9::16::13::15::(E.drop 9++[13])) 9 :=
    terminal16_normal_step _ 7 16 h3 (by decide) (by decide)
  have h5 : Terminal16State
      (9::16::13::15::(E.drop 9++[13])) 0 :=
    terminal16_normal_step _ 9 9 h4 (by decide) (by decide)
  have h6 : Terminal16State
      (16::13::15::(E.drop 9++[13])) 9 :=
    terminal16_normal_step _ 0 9 h5 (by decide) (by decide)
  have h7 : Terminal16State
      (13::15::(E.drop 9++[13])) 7 :=
    terminal16_normal_step _ 9 16 h6 (by decide) (by decide)
  have h8 : Terminal16State
      (15::(E.drop 9++[13])) 6 :=
    terminal16_normal_step _ 7 13 h7 (by decide) (by decide)
  have hVState : Terminal16State (E.drop 9++[13]) 9 :=
    terminal16_normal_step _ 6 15 h8 (by decide) (by decide)
  have hV : bounded (E.drop 9) := fun a ha => hE a
    (by rw [hEWord]; exact List.mem_append.mpr (Or.inr ha))
  have hResidual : E.drop 9=paddedScan (aligned (B.drop 9) 1 1) 0 1 9 4 := by
    simpa only [hZero,Nat.reduceAdd,Nat.reduceMod] using hData.phase16_residual_map
  obtain ⟨N,hVWord,hN,hm,hNState,hFrame,hTail,hNReverse⟩ :=
    phase16_nine_one_ten_eleven_complete_cut M (E.drop 9) s hs hM
      (by simpa only [hBWord] using hImage) hV hVState
      (by simpa only [hBWord] using hResidual)
  have hPhysical : E=b581EPrefix 0++
      (18::13::(4+(2*s+exitCarry M.reverse 1))::N) :=
    hEWord.trans (congrArg (fun A : List Nat => b581EPrefix 0++A) hVWord)
  have hDropEleven : E.drop 11=(4+(2*s+exitCarry M.reverse 1))::N := by
    have hh := congrArg (fun A : List Nat => A.drop 11) hPhysical
    simpa only [b581EPrefix,Nat.reduceAdd,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hh
  have hReverseEleven : exitCarry (E.drop 11).reverse 1=0 := by
    simpa only [hDropEleven] using hNReverse
  exact ⟨hEPort,N,hVWord,hDropEleven,hN,hm,hNState,hFrame,hTail,hReverseEleven⟩

#print axioms b581_u9_phase16_opposite_complete_cut
end B581U9PhaseSixteenOppositeDataCut
end UniformCapLeftTailDynamics
