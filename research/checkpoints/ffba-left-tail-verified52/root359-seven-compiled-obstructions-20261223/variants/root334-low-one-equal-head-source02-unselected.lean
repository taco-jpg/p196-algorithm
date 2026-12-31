import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! A complete low1/positive-source map with either bounded high inlet
and actual outer inlet0, whose head equals its pad base, has aligned head0 and source head9.
The following source and image ports stay separate.
SOURCE_ONLY_NATIVE_PENDING. -/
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
namespace LowOnePositiveEqualHeadStep

theorem low_one_positive_equal_head_step_general
    (X Z : List Nat) (p h j t : Nat) (hZ : Z≠[]) (hh : h≤1) (hj : j≤1)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 h))
    (hReverse : exitCarry X.reverse h=1)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 h) 0 j
      (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 1 h).reverse j) t=
        p::Z) :
    ∃ T, X=9::T ∧ bounded T ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 h) ∧
      exitCarry T.reverse h=1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 h) 0 j
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 h).reverse j) t=Z := by
  have hXne : X≠[] := by
    intro hNil
    have hLength := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hLength
    simp only [hNil,List.length_nil,List.length_cons] at hLength
    have hZero : Z.length=0 := by omega
    exact hZ (List.length_eq_zero.mp hZero)
  obtain ⟨x,T,hWord⟩ := List.exists_cons_of_ne_nil hXne
  have hx : x≤18 := hX x (by rw [hWord]; exact List.mem_cons_self)
  have hT : bounded T := fun a ha => hX a
    (by rw [hWord]; exact List.mem_cons_of_mem x ha)
  let s := exitCarry T.reverse h
  have hs : s≤1 := exit_bound T.reverse h hh
    (fun a ha => hT a (List.mem_reverse.mp ha))
  have hSource : (x+s)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,s] using hReverse
  let g := (x+1)%10+(x+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned T ((x+1)/10) h
  have hAlign : N152CarrySeparation.NeutralRunInverse.aligned X 1 h=g::G := by
    simp only [hWord,aligned_cons,g,G,s]
  have hg : g≤18 := hImage g (by rw [hAlign]; exact List.mem_cons_self)
  have hG : bounded G := fun a ha => hImage a
    (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse j
  have hu : u≤1 := exit_bound G.reverse j hj
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hHead : g%10+(p+(g+u)/10)=p := by
    have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,u] using he
  have hgZero : g=0 := by omega
  have hxNine : x=9 := by dsimp [g] at hgZero; omega
  have hsOne : s=1 := by dsimp [g] at hgZero; omega
  have hLow : (x+1)/10=1 := by omega
  have hFullWord : X=9::T := by rw [hWord,hxNine]
  have hTImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 h) := by
    simpa only [G,hLow] using hG
  have hTr : exitCarry T.reverse h=1 := hsOne
  have hCut : paddedScan G (g/10) j ((g+u)%10) t=Z := by
    have he := congrArg List.tail hMap
    simpa only [hAlign,padded_scan_cons,Nat.add_zero,u,List.tail_cons] using he
  have hUmod : u%10=u := by omega
  have hTail : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 h) 0 j
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 h).reverse j) t=Z := by
    have he : paddedScan G 0 j u t=Z := by
      simpa only [hgZero,Nat.zero_div,Nat.zero_add,hUmod] using hCut
    simpa only [u,G,hLow] using he
  exact ⟨T,hFullWord,hT,hTImage,hTr,hTail⟩

theorem low_one_positive_equal_head_step
    (X Z : List Nat) (p j t : Nat) (hZ : Z≠[]) (hj : j≤1)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 j
      (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse j) t=
        p::Z) :
    ∃ T, X=9::T ∧ bounded T ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) ∧
      exitCarry T.reverse 1=1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 j
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse j) t=Z := by
  exact low_one_positive_equal_head_step_general X Z p 1 j t hZ (by decide) hj
    hX hImage hReverse hMap

#print axioms low_one_positive_equal_head_step_general
#print axioms low_one_positive_equal_head_step
end LowOnePositiveEqualHeadStep
end UniformCapLeftTailDynamics
