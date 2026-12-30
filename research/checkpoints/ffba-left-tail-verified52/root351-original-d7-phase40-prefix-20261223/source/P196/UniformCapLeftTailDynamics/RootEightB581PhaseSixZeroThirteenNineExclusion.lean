import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary

/-! The phase6 residual produced by target6 cannot emit the old phase8
prefix13,9 or head14. Original outer1 and source[10,13] remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates AlignedPaddedNineBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseSixZeroThirteenNineExclusion

theorem phase6_terminal_nine_zero_reverse_equal_nine_impossible
    (A R : List Nat)
    (hState : Terminal16State (A++[10,13]) 9)
    (hMap : AlignedPaddedState A (9::R) 0 1 0 9 2 0)
    (hExact : paddedScan (aligned A 0 1) 1 0
      (8+exitCarry (aligned A 0 1).reverse 0) 2=9::R) : False := by
  have hANe : A≠[] := by
    intro hn
    have hh := hMap.source_reverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨x,T,hWord⟩ : ∃ x T, A=x::T := by
    cases A with
    | nil => exact False.elim (hANe rfl)
    | cons x T => exact ⟨x,T,rfl⟩
  have hLower : 9≤x+1 := by
    have hh := (terminal16_head_bounds (A++[10,13]) 9 hState).1
    simpa only [hWord,List.cons_append,List.headD_cons] using hh
  have hT : bounded T := fun a ha => hMap.source_bounded a
    (by rw [hWord]; exact List.mem_cons_of_mem x ha)
  let s := exitCarry T.reverse 1
  have hs : s≤1 := exit_bound T.reverse 1 (by decide)
    (fun a ha => hT a (List.mem_reverse.mp ha))
  have hSource : (x+s)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,s]
      using hMap.source_reverse
  let g := x%10+(x+s)%10
  let G := aligned T (x/10) 1
  have hForm : aligned A 0 1=g::G := by
    simp only [hWord,aligned_cons,Nat.add_zero,g,G,s]
  have hG : bounded G := fun a ha => hMap.image_bounded a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hHead : (g+1)%10+(8+(g+u)/10)=9 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hExact
    simpa only [hForm,padded_scan_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,u] using hh
  have hGDef : g=x%10+(x+s)%10 := rfl
  omega

theorem phase6_terminal_zero_target_thirteen_nine_impossible
    (X R : List Nat)
    (hState : Terminal16State (X++[10,13]) 0)
    (hMap : AlignedPaddedState X (13::9::R) 0 1 0 4 2 0)
    (hExact : paddedScan (aligned X 0 1) 1 0
      (3+exitCarry (aligned X 0 1).reverse 0) 2=13::9::R) : False := by
  obtain ⟨x,A,s,g,u,i,hWord,hx,hs,hg,hu,hi,hA,hReverse,hSource,hGDef,
      hImage,hImageReverse,hCases,hCut⟩ :=
    aligned_padded_nine_step X (9::R) 0 1 0 4 2 0 hMap (by simp)
  have hForm : aligned X 0 1=g::aligned A ((x+0)/10) 1 := by
    rw [hWord,aligned_cons,hReverse,←hGDef]
  have hImageWhole : exitCarry (aligned X 0 1).reverse 0=(g+u)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,hImageReverse]
  have hHead : (g+1)%10+(3+(g+u)/10)=13 := by
    have hh := congrArg (fun Y : List Nat => Y.headD 0) hExact
    simpa only [hImageWhole,hForm,padded_scan_cons,List.headD_cons] using hh
  have hValues : x=9 ∧ s=0 ∧ g=18 := by omega
  obtain ⟨hX,hS,hG⟩ := hValues
  have hASource : exitCarry A.reverse 1=0 := hReverse.trans hS
  have hAImage : bounded (aligned A 0 1) := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hImage
  have hAImageReverse : exitCarry (aligned A 0 1).reverse 0=u := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hImageReverse
  have hAState : Terminal16State (A++[10,13]) 9 :=
    terminal16_normal_step (A++[10,13]) 0 9
      (by simpa only [hWord,hX,List.cons_append] using hState)
      (by decide) (by decide)
  have hGForward : (g+i)/10=1 := by omega
  have hPad : (g+u)%10=8+u := by omega
  have hNormalized : paddedScan (aligned A 0 1) 1 0 (8+u) 2=9::R := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv,hGForward,hPad] using hCut
  have hAExact : paddedScan (aligned A 0 1) 1 0
      (8+exitCarry (aligned A 0 1).reverse 0) 2=9::R := by
    simpa only [←hAImageReverse] using hNormalized
  have hAMap : AlignedPaddedState A (9::R) 0 1 0 9 2 0 :=
    { source_bounded := hA
      image_bounded := hAImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hASource
      source_reverse_bit := by decide
      scan := ⟨1,8+exitCarry (aligned A 0 1).reverse 0,
        by decide,by omega,hAExact⟩ }
  exact phase6_terminal_nine_zero_reverse_equal_nine_impossible
    A R hAState hAMap hAExact

theorem phase6_zero_source_target_fourteen_impossible
    (X R : List Nat)
    (hMap : AlignedPaddedState X (14::R) 0 1 0 4 2 0)
    (hExact : paddedScan (aligned X 0 1) 1 0
      (3+exitCarry (aligned X 0 1).reverse 0) 2=14::R) : False := by
  have hXNe : X≠[] := by
    intro hn
    have hh := hMap.source_reverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨x,A,hWord⟩ : ∃ x A, X=x::A := by
    cases X with
    | nil => exact False.elim (hXNe rfl)
    | cons x A => exact ⟨x,A,rfl⟩
  let g := x%10+(x+exitCarry A.reverse 1)%10
  let G := aligned A (x/10) 1
  have hForm : aligned X 0 1=g::G := by
    simp only [hWord,aligned_cons,Nat.add_zero,g,G]
  have hWholeCarry : exitCarry (g::G).reverse 0≤1 := by
    have hh := exit_bound (aligned X 0 1).reverse 0 (by decide)
      (fun a ha => hMap.image_bounded a (List.mem_reverse.mp ha))
    simpa only [hForm] using hh
  have hHead : (g+1)%10+(3+exitCarry (g::G).reverse 0)=14 := by
    have hh := congrArg (fun Y : List Nat => Y.headD 0) hExact
    simpa only [hForm,padded_scan_cons,List.headD_cons] using hh
  have hMod : (g+1)%10<10 := Nat.mod_lt _ (by decide)
  omega

#print axioms phase6_terminal_nine_zero_reverse_equal_nine_impossible
#print axioms phase6_terminal_zero_target_thirteen_nine_impossible
#print axioms phase6_zero_source_target_fourteen_impossible
end B581PhaseSixZeroThirteenNineExclusion
end UniformCapLeftTailDynamics
