import P196.UniformCapLeftTailDynamics.RootEightB581Row107FourThirteenCoupled

/-! The Q9D head4 branch cannot have following Q11 head9.
The exact phase8 outer inlet1 is retained at its extremal head equation.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B581Row107FourThirteenCoupled
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107FourThirteenFourNineExclusion

theorem phase8_positive_low_zero_head_fourteen_impossible
    (X A : List Nat)
    (hX : bounded X)
    (hImage : bounded (aligned X 0 0))
    (hSource : exitCarry X.reverse 0=1)
    (hMap : paddedScan (aligned X 0 0) 1 0
      (4+exitCarry (aligned X 0 0).reverse 0) 8=(14::A)++[16]) :
    False := by
  cases X with
  | nil =>
    have hh : (0:Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hSource
    omega
  | cons x T =>
    have hx : x≤18 := hX x List.mem_cons_self
    have hT : bounded T := fun z hz => hX z (List.mem_cons_of_mem x hz)
    let s := exitCarry T.reverse 0
    have hs : s≤1 := exit_bound T.reverse 0 (by decide)
      (fun z hz => hT z (List.mem_reverse.mp hz))
    have hSourceCell : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
    let g := x%10+(x+s)%10
    let G := aligned T (x/10) 0
    have hForm : aligned (x::T) 0 0=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hG : bounded G := fun z hz => hImage z
      (by rw [hForm]; exact List.mem_cons_of_mem g hz)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hgBound : g≤17 := by
      dsimp only [g]
      omega
    have hHead : (g+1)%10+(4+(g+u)/10)=14 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hMap
      simpa only [hForm,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,List.cons_append,List.headD_cons,u] using hh
    omega

theorem four_thirteen_coupled_four_not_nine
    (Z H U : List Nat)
    (hCoupled : FourThirteenCoupledCases Z H U)
    (hHFour : H.headD 0=4) :
    U.headD 0≠9 := by
  intro hUNine
  rcases hCoupled with
    ⟨T,A,hZ,hZero,hTState,hTMap,hTExact,hAState,hAMap,hAExact⟩ |
    ⟨T,A,hZ,hFour,hTState,hTMap,hTExact,hAState,hAMap,hAExact⟩
  · have hBad : (0:Nat)=4 := by
      simpa only [hZero,List.headD_cons] using hHFour
    omega
  · cases U with
    | nil =>
      change (0:Nat)=9 at hUNine
      omega
    | cons u D =>
      have hu : u=9 := by simpa only [List.headD_cons] using hUNine
      have hNineMap : AlignedPaddedState A (9::(D++[10])) 0 1 1 1 4 1 := by
        simpa only [hu,List.cons_append] using hAMap
      have hNonempty : D++[10]≠[] := by
        intro hn
        have hh := congrArg List.length hn
        simp only [List.length_append,List.length_cons,List.length_nil] at hh
        omega
      obtain ⟨a,E,s,k,hWord,ha,hs,hk,hCell,hNext⟩ :=
        aligned_padded_normal_step A (D++[10]) 0 1 1 1 4 1 8
          hNineMap hNonempty (by decide) (by decide)
      have haUpper : a≤15 := by
        have hh := (terminal16_head_bounds (A++[16,16]) 5 hAState).2
        simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
      have haFourteen : a=14 := by omega
      have hExact : paddedScan (aligned T 0 0) 1 0
          (4+exitCarry (aligned T 0 0).reverse 0) 8=(14::E)++[16] := by
        simpa only [hWord,haFourteen] using hTExact
      exact phase8_positive_low_zero_head_fourteen_impossible T E
        hTMap.source_bounded hTMap.image_bounded hTMap.source_reverse hExact

end B581Row107FourThirteenFourNineExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107FourThirteenFourNineExclusion.phase8_positive_low_zero_head_fourteen_impossible
#print axioms UniformCapLeftTailDynamics.B581Row107FourThirteenFourNineExclusion.four_thirteen_coupled_four_not_nine
