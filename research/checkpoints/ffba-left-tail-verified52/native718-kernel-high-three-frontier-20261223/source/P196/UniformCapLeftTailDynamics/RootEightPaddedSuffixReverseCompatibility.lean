import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact residual padded maps and reverse-port boundary constraints.
No inverse, finite checker or census is evaluated. The residual word and
its reverse inlet remain fixed throughout each implication.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseThirtyEightZeroScanReverseObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PaddedSuffixReverseCompatibility

def prefixSeamPad : List Nat → Nat → Nat → Nat
  | [], _, p => p
  | a::A, r, _ =>
      prefixSeamPad A r ((a+exitCarry A.reverse r)%10)

theorem padded_scan_append_drop
    (G H : List Nat) (i j p t : Nat) :
    (paddedScan (G++H) i j p t).drop G.length=
      paddedScan H (exitCarry G i) j
        (prefixSeamPad G (exitCarry H.reverse j) p) t := by
  induction G generalizing i p with
  | nil =>
    simp only [List.nil_append,List.length_nil,List.drop_zero,exitCarry,prefixSeamPad]
  | cons g G ih =>
    have hr : exitCarry (G++H).reverse j=
        exitCarry G.reverse (exitCarry H.reverse j) := by
      rw [List.reverse_append,exit_append]
    simpa only [List.cons_append,List.length_cons,padded_scan_cons,
      List.drop_succ_cons,exitCarry,prefixSeamPad,hr] using
      (ih ((g+i)/10) ((g+exitCarry (G++H).reverse j)%10))

private theorem terminal16_reverse_zero_state_bound
    (U : List Nat) (b : Nat) (hU : bounded U)
    (hState : Terminal16State U b)
    (hReverse : exitCarry U.reverse 1=0) : b≤9 := by
  by_cases hb : b≤9
  · exact hb
  · cases U with
    | nil =>
      change (1 : Nat)=0 at hReverse
      cases hReverse
    | cons a A =>
      have ha : a≤18 := hU a List.mem_cons_self
      have hA : bounded A := fun x hx => hU x (List.mem_cons_of_mem a hx)
      have hr : exitCarry A.reverse 1≤1 :=
        exit_bound A.reverse 1 (by decide)
          (fun x hx => hA x (List.mem_reverse.mp hx))
      have hZero : (a+exitCarry A.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hReverse
      have hHead := (terminal16_head_bounds (a::A) b hState).1
      have hLower : b≤a+1 := by
        simpa only [List.cons_append,List.headD_cons] using hHead
      have hCell : a=b-1 := by omega
      have hTailZero : exitCarry A.reverse 1=0 := by omega
      have hDeficit : Terminal16State ((b-1)::A) b := by
        simpa only [hCell] using hState
      exact False.elim
        (terminal16_deficit_reverse_zero_impossible A b (by omega) hDeficit hTailZero)

private theorem padded_zero_reverse_zero
    (H U : List Nat) (hH : bounded H) (hU : bounded U)
    (hSource : exitCarry H.reverse 0=1)
    (hMap : paddedScan H 0 0 0 2=U) :
    exitCarry U.reverse 1=0 := by
  have hOutBound : exitCarry U.reverse 1≤1 :=
    exit_bound U.reverse 1 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx))
  by_cases hZero : exitCarry U.reverse 1=0
  · exact hZero
  · have hOne : exitCarry U.reverse 1=1 := by omega
    have hG : bounded (H++[2,8]) := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hH x hx
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl <;> decide
    have hIn : exitCarry (H++[2,8]).reverse 0=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hSource
    have hEmbed := phase38_padded_two_tail_embedding H 0 0 0 2
      hH (by decide) (by decide) (by decide)
    have hScan : phase38Scan (H++[2,8]) 0 0=U++[10,16] := by
      simpa only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.reduceAdd,hMap]
        using hEmbed
    have hImage : bounded (phase38Scan (H++[2,8]) 0 0) := by
      rw [hScan]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hU x hx
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl <;> decide
    have hOut : exitCarry (phase38Scan (H++[2,8]) 0 0).reverse 1=1 := by
      rw [hScan]
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv] using hOne
    exact False.elim
      (phase38_zero_scan_reverse_one_impossible (H++[2,8]) hG hImage hIn hOut)

theorem padded_seam_endpoint_constraints
    (H U : List Nat) (i p : Nat)
    (hH : bounded H) (hU : bounded U) (hi : i≤1)
    (hMap : paddedScan H i 0 p 2=U) :
    (p+i<exitCarry H.reverse 0 → exitCarry U.reverse 1=0) ∧
    (exitCarry H.reverse 0+10≤p+i → exitCarry U.reverse 1=1) := by
  have hSourceBound : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  have hOutBound : exitCarry U.reverse 1≤1 :=
    exit_bound U.reverse 1 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx))
  constructor
  · intro hSmall
    have hiZero : i=0 := by omega
    have hpZero : p=0 := by omega
    have hSource : exitCarry H.reverse 0=1 := by omega
    have hZeroMap : paddedScan H 0 0 0 2=U := by
      simpa only [hiZero,hpZero] using hMap
    exact padded_zero_reverse_zero H U hH hU hSource hZeroMap
  · intro hLarge
    by_cases hZero : exitCarry U.reverse 1=0
    · let b := p+i-exitCarry H.reverse 0
      have hBase : p+i=b+exitCarry H.reverse 0 := by
        dsimp [b]
        omega
      have hBaseLarge : 10≤b := by
        dsimp [b]
        omega
      have hTerminal0 := padded_terminal16_state H U i 0 p 2 b hH hi
        (by decide) (by decide) hBase hMap.symm
      have hTerminal : Terminal16State (U++[10]) b := by
        simpa only [Nat.add_zero,Nat.reduceAdd] using hTerminal0
      have hBound : bounded (U++[10]) := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hU x hx
        · have hx10 : x=10 := List.mem_singleton.mp hx
          simpa only [hx10] using (show (10 : Nat)≤18 by decide)
      have hReverse : exitCarry (U++[10]).reverse 1=0 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hZero
      have hBaseSmall :=
        terminal16_reverse_zero_state_bound (U++[10]) b hBound hTerminal hReverse
      omega
    · omega

#print axioms padded_scan_append_drop
#print axioms terminal16_reverse_zero_state_bound
#print axioms padded_zero_reverse_zero
#print axioms padded_seam_endpoint_constraints
end PaddedSuffixReverseCompatibility
end UniformCapLeftTailDynamics
