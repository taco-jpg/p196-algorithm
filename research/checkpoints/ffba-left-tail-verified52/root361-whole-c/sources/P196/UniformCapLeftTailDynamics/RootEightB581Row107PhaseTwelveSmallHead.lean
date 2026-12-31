import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveSmallHeadScalar
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveOneHeadExclusion

/-! Complete common row107 phase12 source-head restriction.
The unknown scan inlet remains free; both complete words, original terminal
suffixes, and independent reflected carries are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581Row107PhaseTwelveSmallHeadScalar B581Row107PhaseTwelveOneHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseTwelveSmallHead

theorem complete_phase12_state_one_head_cases
    (U R : List Nat)
    (hUState : Terminal16State (U++[10,13]) 1)
    (hMap : AlignedPaddedState U (R++[4]) 0 1 0 6 2 0)
    (hR : bounded R)
    (hRImage : bounded (aligned R 0 0))
    (hRState : Terminal16State (R++[4,10]) 6)
    (hRReverse : exitCarry R.reverse 0=1)
    (hRImageReverse : exitCarry (aligned R 0 0).reverse 0=1) :
    ∃ x D, U=x::D ∧
      PhaseTwelveSurvivingHeadCase x (exitCarry D.reverse 1) (R.headD 0) := by
  have hRne : R≠[] := by
    intro hNil
    have hBad : (0:Nat)=1 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hRReverse
    omega
  obtain ⟨y,A,hRword⟩ : ∃ y A, R=y::A := by
    cases R with
    | nil => exact False.elim (hRne rfl)
    | cons y A => exact ⟨y,A,rfl⟩
  obtain ⟨i,p,hi,hBalance,hScan⟩ := hMap.scan
  cases U with
  | nil =>
    have hLength := congrArg List.length hScan
    simp only [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      hRword,List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  | cons x D =>
    have hD : bounded D := fun z hz =>
      hMap.source_bounded z (List.mem_cons_of_mem x hz)
    let s := exitCarry D.reverse 1
    have hs : s≤1 := exit_bound D.reverse 1 (by decide)
      (fun z hz => hD z (List.mem_reverse.mp hz))
    have hSourceCell : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using
        hMap.source_reverse
    have hxDiv : x/10=0 := by omega
    let G := aligned D 0 1
    let g := x%10+(x+s)%10
    have hImageForm : aligned (x::D) 0 1=g::G := by
      simp only [aligned_cons,Nat.add_zero,hxDiv,g,s,G]
    have hG : bounded G := fun z hz => hMap.image_bounded z
      (by rw [hImageForm]; exact List.mem_cons_of_mem g hz)
    let v := exitCarry G.reverse 0
    have hv : v≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hBalanceCell : p+i=6+(g+v)/10 := by
      simpa only [hImageForm,List.reverse_cons,exit_append,exitCarry,v] using hBalance
    have hHead : y=(g+i)%10+p := by
      have h := congrArg (fun L : List Nat => L.headD 0) hScan
      have hForward : (g+i)%10+p=y := by
        simpa only [hImageForm,padded_scan_cons,hRword,
          List.cons_append,List.headD_cons] using h
      exact hForward.symm
    have hA : bounded A := fun z hz => hR z
      (by rw [hRword]; exact List.mem_cons_of_mem y hz)
    let t := exitCarry A.reverse 0
    have ht : t≤1 := exit_bound A.reverse 0 (by decide)
      (fun z hz => hA z (List.mem_reverse.mp hz))
    have hTargetCell : (y+t)/10=1 := by
      simpa only [hRword,List.reverse_cons,exit_append,exitCarry,t] using hRReverse
    let J := aligned A (y/10) 0
    have hTargetImageForm : aligned R 0 0=
        (y%10+(y+t)%10)::J := by
      simp only [hRword,aligned_cons,Nat.add_zero,t,J]
    have hJ : bounded J := fun z hz => hRImage z
      (by rw [hTargetImageForm]; exact List.mem_cons_of_mem _ hz)
    let w := exitCarry J.reverse 0
    have hw : w≤1 := exit_bound J.reverse 0 (by decide)
      (fun z hz => hJ z (List.mem_reverse.mp hz))
    have hTargetImageCell : (y%10+(y+t)%10+w)/10=1 := by
      simpa only [hTargetImageForm,List.reverse_cons,exit_append,exitCarry,w] using
        hRImageReverse
    have hy : y≤16 := by
      have h := (terminal16_head_bounds (R++[4,10]) 6 hRState).2
      simpa only [hRword,List.cons_append,List.headD_cons,Nat.reduceAdd] using h
    have hCases := phase12_small_head_cases x s v i p y t w
      hs hv hi ht hw hy hSourceCell
      (by simpa only [g] using hBalanceCell)
      (by simpa only [g] using hHead)
      hTargetCell hTargetImageCell
    rcases hCases with ⟨hxOne,_,_⟩ | hSurvivors
    · exact False.elim (phase12_source_one_row107_impossible D R
        (by simpa only [hxOne] using hUState)
        (by simpa only [hxOne] using hMap)
        hR hRImage hRState hRReverse hRImageReverse)
    · refine ⟨x,D,rfl,?_⟩
      simpa only [s,hRword,List.headD_cons] using hSurvivors

#print axioms complete_phase12_state_one_head_cases
end B581Row107PhaseTwelveSmallHead
end UniformCapLeftTailDynamics
