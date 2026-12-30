import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! A SAME-word phase44/46 consequence for the fourth10/source0 arm.
The phase44 zero base gives the literal target state P++[16,16] at0.
The phase46 low1/outer0 map forces its target reverse-at1 exit0.
Source, image, and target ports remain distinct.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581FourthTenZeroSourcePortExclusion

theorem terminal_zero_low_one_target_reverse_zero
    (P R : List Nat)
    (hP : bounded P) (hR : bounded R)
    (hImage : bounded (aligned P 1 1))
    (hState : Terminal16State (P++[16,16]) 0)
    (hSource : exitCarry P.reverse 1=1)
    (hMap : paddedScan (aligned P 1 1) 0 1
      (1+exitCarry (aligned P 1 1).reverse 1) 4=R) :
    exitCarry R.reverse 1=0 := by
  have hHead := (terminal16_head_bounds (P++[16,16]) 0 hState).2
  cases P with
  | nil =>
    have hBad : (16 : Nat)≤10 := by
      simpa only [List.nil_append,List.cons_append,List.headD_cons,
        Nat.zero_add] using hHead
    omega
  | cons x A =>
    have hA : bounded A := fun a ha => hP a (List.mem_cons_of_mem x ha)
    have hx : x≤10 := by
      simpa only [List.cons_append,List.headD_cons,Nat.zero_add] using hHead
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSourceCell : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
    let g := (x+1)%10+(x+s)%10
    let G := aligned A ((x+1)/10) 1
    have hForm : aligned (x::A) 1 1=g::G := by
      simpa only [g,G,s] using aligned_cons x A 1 1
    have hG : bounded G := by
      intro a ha
      apply hImage a
      rw [hForm]
      exact List.mem_cons_of_mem g ha
    let u := exitCarry G.reverse 1
    have hu : u≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hg : g≤2 := by
      dsimp only [g]
      omega
    have hImageReverse :
        exitCarry (aligned (x::A) 1 1).reverse 1=(g+u)/10 := by
      simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
    have hImageCellZero : (g+u)/10=0 := by omega
    have hImageZero : exitCarry (aligned (x::A) 1 1).reverse 1=0 :=
      hImageReverse.trans hImageCellZero
    cases R with
    | nil =>
      have hLength := congrArg List.length hMap
      rw [padded_scan_length,List.length_nil] at hLength
      omega
    | cons y B =>
      have hB : bounded B := fun b hb => hR b (List.mem_cons_of_mem y hb)
      let v := exitCarry B.reverse 1
      have hv : v≤1 := exit_bound B.reverse 1 (by decide)
        (fun b hb => hB b (List.mem_reverse.mp hb))
      have hOutput : y=g%10+1 := by
        have hh := congrArg (fun V : List Nat => V.headD 0) hMap
        rw [hImageZero] at hh
        simpa only [hForm,padded_scan_cons,
          List.headD_cons,Nat.add_zero] using hh.symm
      have hy : y≤3 := by omega
      have hCell : (y+v)/10=0 := by omega
      simpa only [List.reverse_cons,exit_append,exitCarry,v] using hCell

theorem phase44_zero_base_phase46_reverse_zero
    (S P R : List Nat)
    (hP : bounded P) (hR : bounded R)
    (hPhase44Image : bounded (aligned S 1 0))
    (hPhase46Image : bounded (aligned P 1 1))
    (hSource : exitCarry P.reverse 1=1)
    (hPhase44 : paddedScan (aligned S 1 0) 0 0
      (exitCarry (aligned S 1 0).reverse 0) 8=P++[16])
    (hPhase46 : paddedScan (aligned P 1 1) 0 1
      (1+exitCarry (aligned P 1 1).reverse 1) 4=R) :
    Terminal16State (P++[16,16]) 0 ∧ exitCarry R.reverse 1=0 := by
  have hEmbedded := padded_terminal16_state
    (aligned S 1 0) (P++[16]) 0 0
    (exitCarry (aligned S 1 0).reverse 0) 8 0
    hPhase44Image (by decide) (by decide) (by decide)
    (by omega) hPhase44.symm
  have hState : Terminal16State (P++[16,16]) 0 := by
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hEmbedded
  exact ⟨hState,terminal_zero_low_one_target_reverse_zero P R
    hP hR hPhase46Image hState hSource hPhase46⟩

#print axioms terminal_zero_low_one_target_reverse_zero
#print axioms phase44_zero_base_phase46_reverse_zero
end B581FourthTenZeroSourcePortExclusion
end UniformCapLeftTailDynamics
