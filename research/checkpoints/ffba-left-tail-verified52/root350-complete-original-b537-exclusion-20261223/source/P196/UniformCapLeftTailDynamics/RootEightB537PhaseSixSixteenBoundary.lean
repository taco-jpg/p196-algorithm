import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedTenBoundary

/-! Complete phase6 obstructions needed by the original raw26 prefix.
The source terminal state and the independent positive image carry
are both used in the terminal2 branch. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseSixSixteenBoundary

theorem outer_one_base_five_sixteen_impossible
    (G R : List Nat) (hG : bounded G)
    (hMap : paddedScan G 1 0 (5+exitCarry G.reverse 0) 2=16::R) :
    False := by
  have hPort : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  cases G with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simp [paddedScan,digits,exitCarry] at hHead
  | cons g T =>
    have hHead : (g+1)%10+(5+exitCarry (g::T).reverse 0)=16 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [padded_scan_cons,List.headD_cons] using hEq
    omega

theorem terminal_two_positive_image_three_eight_impossible
    (X R : List Nat) (d : Nat) (hd : d=3 ∨ d=8)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0=1)
    (hTerminal : Terminal16State (X++[10,13]) 2)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 0 0 0 2=d::R) :
    False := by
  cases X with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry]
      at hImageReverse
  | cons x A =>
    have hx12 : x≤12 := by
      have hBound := (terminal16_head_bounds ((x::A)++[10,13]) 2 hTerminal).2
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := (x+0)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+0)/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
      simp only [aligned_cons,g,G,s]
    have hg : g≤18 := hImage g
      (by rw [hAlign]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hImagePort : (g+u)/10=1 := by
      simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u]
        using hImageReverse
    have hHead : g%10=d := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
    dsimp [g] at hHead hImagePort
    rcases hd with hd | hd <;> omega

#print axioms outer_one_base_five_sixteen_impossible
#print axioms terminal_two_positive_image_three_eight_impossible
end B537PhaseSixSixteenBoundary
end UniformCapLeftTailDynamics
