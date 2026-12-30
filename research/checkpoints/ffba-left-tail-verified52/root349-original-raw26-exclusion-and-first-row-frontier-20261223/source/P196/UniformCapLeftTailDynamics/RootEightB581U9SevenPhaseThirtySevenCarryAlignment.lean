import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! SAME phase34/36 residuals exclude the sole reflected crossing
at b=9 in the subsequent phase37 source word. The literal terminal
[16,16] border and both complete suffix maps remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseThirtySevenCarryAlignment

theorem phase34_terminal_three_positive_source_head_le_eleven
    (V P : List Nat)
    (hV : bounded V) (hImage : bounded (aligned V 1 1))
    (hVNe : V≠[]) (hPNe : P≠[])
    (hState : Terminal16State (V++[16,16]) 3)
    (hReverse : exitCarry V.reverse 1=1)
    (hMap : paddedScan (aligned V 1 1) 0 1
      (4+exitCarry (aligned V 1 1).reverse 1) 4=P++[10]) :
    P.headD 0≤11 := by
  obtain ⟨x,A,hVWord⟩ : ∃ x A, V=x::A := by
    cases V with
    | nil => exact False.elim (hVNe rfl)
    | cons x A => exact ⟨x,A,rfl⟩
  obtain ⟨p,L,hPWord⟩ : ∃ p L, P=p::L := by
    cases P with
    | nil => exact False.elim (hPNe rfl)
    | cons p L => exact ⟨p,L,rfl⟩
  have hA : bounded A := fun a ha => hV a
    (by rw [hVWord]; exact List.mem_cons_of_mem x ha)
  let s := exitCarry A.reverse 1
  have hs : s≤1 := exit_bound A.reverse 1 (by decide)
    (fun a ha => hA a (List.mem_reverse.mp ha))
  have hSource : (x+s)/10=1 := by
    simpa only [hVWord,List.reverse_cons,exit_append,exitCarry,s] using hReverse
  have hx : x≤13 := by
    have hh := (terminal16_head_bounds (V++[16,16]) 3 hState).2
    simpa only [hVWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hExcessFollowing : x=13 → s=0 := by
    intro hThirteen
    by_cases hZero : s=0
    · exact hZero
    · have hOne : s=1 := by omega
      have hTail : bounded (A++[16,16]) := by
        intro a ha
        rcases List.mem_append.mp ha with ha|ha
        · exact hA a ha
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
          rcases ha with rfl|rfl <;> decide
      have hTailReverse : exitCarry (A++[16,16]).reverse 1=1 :=
        (terminal_sixteen_sixteen_reverse_one A).trans hOne
      have hExcess : Terminal16State ((3+10)::(A++[16,16])) 3 := by
        simpa only [hVWord,hThirteen,List.cons_append] using hState
      exact False.elim
        (terminal16_excess_reverse_impossible (A++[16,16]) 3
          hExcess hTail hTailReverse)
  let g := (x+1)%10+(x+s)%10
  let G := aligned A ((x+1)/10) 1
  have hg : g≤7 := by
    by_cases hThirteen : x=13
    · have hZero := hExcessFollowing hThirteen
      dsimp only [g]
      omega
    · dsimp only [g]
      omega
  have hForm : aligned V 1 1=g::G := by
    simp only [hVWord,aligned_cons,g,G,s]
  have hG : bounded G := fun a ha => hImage a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse 1
  have hu : u≤1 := exit_bound G.reverse 1 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hCell : g%10+(4+(g+u)/10)=p := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hMap
    rw [hForm,padded_scan_cons] at hh
    simpa only [hPWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,u,Nat.add_zero] using hh
  have hp : p≤11 := by omega
  simpa only [hPWord,List.headD_cons] using hp

theorem phase34_phase36_double_positive_forces_zero
    (V P Z : List Nat)
    (hV : bounded V) (hP : bounded P) (hZ : bounded Z)
    (hImage34 : bounded (aligned V 1 1))
    (hImage36 : bounded (aligned P 1 1))
    (hVNe : V≠[]) (hPNe : P≠[])
    (hState : Terminal16State (V++[16,16]) 3)
    (hVReverse : exitCarry V.reverse 1=1)
    (hPReverse : exitCarry P.reverse 1=1)
    (h34 : paddedScan (aligned V 1 1) 0 1
      (4+exitCarry (aligned V 1 1).reverse 1) 4=P++[10])
    (h36 : paddedScan (aligned P 1 1) 0 0
      (4+exitCarry (aligned P 1 1).reverse 0) 2=Z++[4]) :
    exitCarry Z.reverse 0=0 := by
  have hPHead := phase34_terminal_three_positive_source_head_le_eleven
    V P hV hImage34 hVNe hPNe hState hVReverse h34
  obtain ⟨p,A,hPWord⟩ : ∃ p A, P=p::A := by
    cases P with
    | nil => exact False.elim (hPNe rfl)
    | cons p A => exact ⟨p,A,rfl⟩
  have hp : p≤11 := by simpa only [hPWord,List.headD_cons] using hPHead
  have hA : bounded A := fun a ha => hP a
    (by rw [hPWord]; exact List.mem_cons_of_mem p ha)
  let s := exitCarry A.reverse 1
  have hs : s≤1 := exit_bound A.reverse 1 (by decide)
    (fun a ha => hA a (List.mem_reverse.mp ha))
  have hSource : (p+s)/10=1 := by
    simpa only [hPWord,List.reverse_cons,exit_append,exitCarry,s] using hPReverse
  let g := (p+1)%10+(p+s)%10
  let G := aligned A ((p+1)/10) 1
  have hg : g≤4 := by dsimp only [g]; omega
  have hForm : aligned P 1 1=g::G := by
    simp only [hPWord,aligned_cons,g,G,s]
  have hG : bounded G := fun a ha => hImage36 a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  cases Z with
  | nil => rfl
  | cons z L =>
      have hL : bounded L := fun a ha => hZ a (List.mem_cons_of_mem z ha)
      have hCell : g%10+(4+(g+u)/10)=z := by
        have hh := congrArg (fun W : List Nat => W.headD 0) h36
        rw [hForm,padded_scan_cons] at hh
        simpa only [List.cons_append,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry,u,Nat.add_zero] using hh
      have hz : z≤8 := by omega
      have hLBit : exitCarry L.reverse 0≤1 := exit_bound L.reverse 0 (by decide)
        (fun a ha => hL a (List.mem_reverse.mp ha))
      have hZero : (z+exitCarry L.reverse 0)/10=0 := by omega
      simpa only [List.reverse_cons,exit_append,exitCarry] using hZero

theorem phase37_three_bit_carry_alignment
    (sigma tau rho zeta : Nat)
    (hSigma : sigma≤1) (hTau : tau≤1) (hRho : rho≤1) (hZeta : zeta≤1)
    (hBoundary : sigma=0 → tau=1 → rho=1 → zeta=0) :
    (6+4*sigma+2*tau+rho)/10=sigma ∧
      (6+4*sigma+2*tau+rho+zeta)/10=sigma ∧
      (6+4*sigma+2*tau+rho)%10+
        (6+4*sigma+2*tau+rho+zeta)%10=
        12*(1-sigma)+4*tau+2*rho+zeta := by
  have hForward : (6+4*sigma+2*tau+rho)/10=sigma := by omega
  have hReflected : (6+4*sigma+2*tau+rho+zeta)/10=sigma := by
    by_cases hZero : sigma=0
    · by_cases hTauOne : tau=1
      · by_cases hRhoOne : rho=1
        · have hZetaZero := hBoundary hZero hTauOne hRhoOne
          omega
        · omega
      · omega
    · omega
  have hComplement : sigma+(1-sigma)=1 := by omega
  exact ⟨hForward,hReflected,by omega⟩

#print axioms phase34_terminal_three_positive_source_head_le_eleven
#print axioms phase34_phase36_double_positive_forces_zero
#print axioms phase37_three_bit_carry_alignment
end B581U9SevenPhaseThirtySevenCarryAlignment
end UniformCapLeftTailDynamics
