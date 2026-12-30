import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoZeroArmFourCut

/-! Phase2 source-six is incompatible with both retained phase4 stems.
Every scan uses the original high0/reflected0 ports and source10/target16.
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
namespace B581PhaseTwoSourceSixExclusion

theorem phase2_low_one_zero_reverse_head_bound
    (F J : List Nat) (b p y : Nat) (hb : b≤9)
    (hState : Terminal16State (F++[10]) b)
    (hF : bounded F) (hImage : bounded (aligned F 1 0))
    (hReverse : exitCarry F.reverse 0=0)
    (hExact : paddedScan (aligned F 1 0) 0 0
      (p+exitCarry (aligned F 1 0).reverse 0) 8=y::(J++[16])) :
    2*b+p≤y+10 := by
  have hFNe : F≠[] := by
    intro hn
    have hh := congrArg List.length hExact
    simp only [hn,padded_scan_length,aligned_length,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  obtain ⟨x,T,hWord⟩ : ∃ x T, F=x::T := by
    cases F with
    | nil => exact False.elim (hFNe rfl)
    | cons x T => exact ⟨x,T,rfl⟩
  have hx : x≤18 := hF x
    (by rw [hWord]; exact List.mem_cons_self)
  have hLower : b≤x+1 := by
    have hh := (terminal16_head_bounds (F++[10]) b hState).1
    simpa only [hWord,List.cons_append,List.headD_cons] using hh
  have hT : bounded T := fun a ha => hF a
    (by rw [hWord]; exact List.mem_cons_of_mem x ha)
  let s := exitCarry T.reverse 0
  have hs : s≤1 := exit_bound T.reverse 0 (by decide)
    (fun a ha => hT a (List.mem_reverse.mp ha))
  have hSourceCell : (x+s)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,s] using hReverse
  let g := (x+1)%10+(x+s)%10
  let G := aligned T ((x+1)/10) 0
  have hForm : aligned F 1 0=g::G := by
    simp only [hWord,aligned_cons,g,G,s]
  have hg : g≤18 := hImage g
    (by rw [hForm]; exact List.mem_cons_self)
  have hG : bounded G := fun a ha => hImage a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hHead : g%10+(p+(g+u)/10)=y := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hExact
    simpa only [hForm,padded_scan_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,Nat.add_zero,u] using hh
  have hGDef : g=(x+1)%10+(x+s)%10 := rfl
  omega

theorem phase2_source_six_target_ten_reverse_zero_impossible
    (E J : List Nat)
    (hState : Terminal16State (E++[10]) 6)
    (hMap : AlignedPaddedState E (10::(J++[16])) 0 0 0 4 8 1)
    (hExact : paddedScan (aligned E 0 0) 1 0
      (3+exitCarry (aligned E 0 0).reverse 0) 8=10::(J++[16]))
    (hTargetReverse : exitCarry J.reverse 1=0) : False := by
  obtain ⟨x,F,s,k,hWord,hx,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step E (J++[16]) 0 0 0 4 8 1 6
      hMap (by simp) (by decide) (by decide)
  have hUpper : x≤16 := by
    have hh := (terminal16_head_bounds (E++[10]) 6 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hValues : x=13 ∧ s=0 := by omega
  obtain ⟨hX,hS⟩ := hValues
  have hFMap : AlignedPaddedState F (J++[16]) 1 0 0 6 8 0 := by
    simpa only [hS] using hTail
  have hFState : Terminal16State (F++[10]) 7 :=
    terminal16_normal_step (F++[10]) 6 13
      (by simpa only [hWord,hX,List.cons_append] using hState)
      (by decide) (by decide)
  let u := exitCarry (aligned F 1 0).reverse 0
  have hu : u≤1 := exit_bound (aligned F 1 0).reverse 0 (by decide)
    (fun a ha => hFMap.image_bounded a (List.mem_reverse.mp ha))
  have hForm : aligned E 0 0=6::aligned F 1 0 := by
    simp only [hWord,hX,aligned_cons,hFMap.source_reverse,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hImageReverse : exitCarry (aligned E 0 0).reverse 0=0 := by
    calc
      exitCarry (aligned E 0 0).reverse 0=(6+u)/10 := by
        simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
      _=0 := by omega
  have hCut : 10::paddedScan (aligned F 1 0) 0 0
      ((6+u)%10) 8=10::(J++[16]) := by
    have hh := hExact
    rw [hImageReverse,hForm,padded_scan_cons] at hh
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  have hPad : (6+u)%10=6+u := by omega
  have hFExact : paddedScan (aligned F 1 0) 0 0
      (6+exitCarry (aligned F 1 0).reverse 0) 8=J++[16] := by
    simpa only [hPad] using (List.cons.inj hCut).2
  have hJNe : J≠[] := by
    intro hn
    have hh := hTargetReverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨y,T,hJWord⟩ : ∃ y T, J=y::T := by
    cases J with
    | nil => exact False.elim (hJNe rfl)
    | cons y T => exact ⟨y,T,rfl⟩
  have hYUpper : y≤9 := by
    have hh : (y+exitCarry T.reverse 1)/10=0 := by
      simpa only [hJWord,List.reverse_cons,exit_append,exitCarry] using hTargetReverse
    omega
  have hFExactCons : paddedScan (aligned F 1 0) 0 0
      (6+exitCarry (aligned F 1 0).reverse 0) 8=y::(T++[16]) := by
    simpa only [hJWord,List.cons_append] using hFExact
  have hBound := phase2_low_one_zero_reverse_head_bound F T 7 6 y
    (by decide) hFState hFMap.source_bounded hFMap.image_bounded
    hFMap.source_reverse hFExactCons
  omega


theorem phase2_source_six_target_twelve_eleven_impossible
    (E T : List Nat)
    (hState : Terminal16State (E++[10]) 6)
    (hMap : AlignedPaddedState E (12::11::(T++[16])) 0 0 0 4 8 1)
    (hExact : paddedScan (aligned E 0 0) 1 0
      (3+exitCarry (aligned E 0 0).reverse 0) 8=12::11::(T++[16])) : False := by
  obtain ⟨x,F,s,k,hWord,hx,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step E (11::(T++[16])) 0 0 0 4 8 1 8
      hMap (by simp) (by decide) (by decide)
  have hUpper : x≤16 := by
    have hh := (terminal16_head_bounds (E++[10]) 6 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hValues : x=14 ∧ s=0 := by omega
  obtain ⟨hX,hS⟩ := hValues
  have hFMap : AlignedPaddedState F (11::(T++[16])) 1 0 0 8 8 0 := by
    simpa only [hS] using hTail
  have hFState : Terminal16State (F++[10]) 8 :=
    terminal16_normal_step (F++[10]) 6 14
      (by simpa only [hWord,hX,List.cons_append] using hState)
      (by decide) (by decide)
  let u := exitCarry (aligned F 1 0).reverse 0
  have hu : u≤1 := exit_bound (aligned F 1 0).reverse 0 (by decide)
    (fun a ha => hFMap.image_bounded a (List.mem_reverse.mp ha))
  have hForm : aligned E 0 0=8::aligned F 1 0 := by
    simp only [hWord,hX,aligned_cons,hFMap.source_reverse,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hImageReverse : exitCarry (aligned E 0 0).reverse 0=0 := by
    calc
      exitCarry (aligned E 0 0).reverse 0=(8+u)/10 := by
        simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
      _=0 := by omega
  have hCut : 12::paddedScan (aligned F 1 0) 0 0
      ((8+u)%10) 8=12::11::(T++[16]) := by
    have hh := hExact
    rw [hImageReverse,hForm,padded_scan_cons] at hh
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  have hPad : (8+u)%10=8+u := by omega
  have hFExact : paddedScan (aligned F 1 0) 0 0
      (8+exitCarry (aligned F 1 0).reverse 0) 8=11::(T++[16]) := by
    simpa only [hPad] using (List.cons.inj hCut).2
  have hBound := phase2_low_one_zero_reverse_head_bound F T 8 8 11
    (by decide) hFState hFMap.source_bounded hFMap.image_bounded
    hFMap.source_reverse hFExact
  omega

#print axioms phase2_low_one_zero_reverse_head_bound
#print axioms phase2_source_six_target_ten_reverse_zero_impossible
#print axioms phase2_source_six_target_twelve_eleven_impossible
end B581PhaseTwoSourceSixExclusion
end UniformCapLeftTailDynamics
