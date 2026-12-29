import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import Lean.PrivateName

/-! Exact excess-zero transport for arbitrary complete terminal16 suffixes.
The reflected source carry and final16 remain in the same word.
No finite search or new actual-orbit premise is used.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseThirtyEightZeroScanReverseObstruction
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "zero_terminal_nonterminal_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_nonterminal_step))

namespace TerminalSixteenExcessZero

private theorem padded_word_nonempty (U : List Nat) : U++[16]≠[] := by
  intro hz
  have hl := congrArg List.length hz
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  omega

/-- The zero following an excess cell fixes the next forward inlet to1.
The reflected pad is the reverse-zero carry of the same remaining source. -/
theorem terminal16_excess_zero_complete_cut
    (U : List Nat) (b : Nat)
    (hstate : Terminal16State ((b+10)::0::U) b) :
    ∃ A, bounded A ∧ exitCarry A.reverse 0≤1 ∧
      U++[16]=phase38Scan A 1 (exitCarry A.reverse 0) := by
  obtain ⟨F,i,p,hF,hi,hs,hm⟩ := hstate
  have hmap : phase38Scan F i p=(b+10)::((0::U)++[16]) := by
    simpa only [List.cons_append] using hm.symm
  obtain ⟨G,hG,hGr,hGmap⟩ :=
    o17_scan_excess_ten_step F ((0::U)++[16]) i p b hF hi
      (padded_word_nonempty (0::U)) hs hmap
  have hzero : phase38Scan G 0 0=0::(U++[16]) := by
    simpa only [List.cons_append] using hGmap.symm
  obtain ⟨g,A,hshape,hg,hA,hNext,hr,hHead,hCut⟩ :=
    zero_terminal_nonterminal_step G (U++[16]) 0 0 0 hG (by decide)
      (padded_word_nonempty U) hzero
  have hReverse : (g+exitCarry A.reverse 0)/10=1 := by
    simpa only [hshape,List.reverse_cons,exit_append,exitCarry] using hGr
  have hgTen : g=10 := by omega
  have hForward : (g+0)/10=1 := by omega
  have hPad : (g+exitCarry A.reverse 0)%10=exitCarry A.reverse 0 := by omega
  refine ⟨A,hA,hr,?_⟩
  simpa only [hForward,hPad] using hCut

theorem terminal16_excess_zero_step
    (U : List Nat) (b : Nat)
    (hstate : Terminal16State ((b+10)::0::U) b) :
    Terminal16State U 1 := by
  obtain ⟨A,hA,hr,hm⟩ := terminal16_excess_zero_complete_cut U b hstate
  refine ⟨A,1,exitCarry A.reverse 0,hA,by decide,?_,hm⟩
  omega

/-- The existing positive low-cell step extends to the exact zero border. -/
theorem terminal16_excess_low_including_zero_step
    (U : List Nat) (b y : Nat) (hy : y≤8)
    (hstate : Terminal16State ((b+10)::y::U) b) :
    Terminal16State U (y+1) := by
  by_cases hz : y=0
  · subst y
    exact terminal16_excess_zero_step U b hstate
  · have hp : 1≤y := by omega
    exact terminal16_excess_low_step U b y hp hy hstate

/-- Retain the original state, its exact normal6 remainder, and the complete
same-source zero cut. The arbitrary output suffix is nonempty and head≤11. -/
theorem terminal16_six_fourteen_zero_complete_cut
    (T : List Nat)
    (hstate : Terminal16State ([6,14,0]++T) 2) :
    Terminal16State ([6,14,0]++T) 2 ∧
      Terminal16State (14::0::T) 4 ∧ Terminal16State T 1 ∧
      T≠[] ∧ T.headD 0≤11 ∧
      ∃ A, bounded A ∧ exitCarry A.reverse 0≤1 ∧
        T++[16]=phase38Scan A 1 (exitCarry A.reverse 0) := by
  have hStart : Terminal16State (6::14::0::T) 2 := by
    simpa only [List.cons_append,List.nil_append] using hstate
  have hNormal : Terminal16State (14::0::T) 4 :=
    terminal16_normal_step (14::0::T) 2 6 hStart (by decide) (by decide)
  have hExcess : Terminal16State ((4+10)::0::T) 4 := hNormal
  have hT : Terminal16State T 1 := terminal16_excess_zero_step T 4 hExcess
  have hBounds := terminal16_head_bounds T 1 hT
  have hNe : T≠[] := by
    intro hn
    have hBad : (16:Nat)≤11 := by
      simpa only [hn,List.nil_append,List.headD_cons,Nat.reduceAdd] using hBounds.2
    omega
  have hHead : T.headD 0≤11 := by
    cases T with
    | nil => exact False.elim (hNe rfl)
    | cons t T =>
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hBounds.2
  exact ⟨hstate,hNormal,hT,hNe,hHead,
    terminal16_excess_zero_complete_cut T 4 hExcess⟩

theorem terminal16_six_fourteen_zero_step
    (T : List Nat) (hstate : Terminal16State ([6,14,0]++T) 2) :
    Terminal16State T 1 :=
  (terminal16_six_fourteen_zero_complete_cut T hstate).2.2.1

#print axioms padded_word_nonempty
#print axioms terminal16_excess_zero_complete_cut
#print axioms terminal16_excess_zero_step
#print axioms terminal16_excess_low_including_zero_step
#print axioms terminal16_six_fourteen_zero_complete_cut
#print axioms terminal16_six_fourteen_zero_step
end TerminalSixteenExcessZero
end UniformCapLeftTailDynamics
