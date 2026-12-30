import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The SAME original J-head5/6 phase12 and phase14 maps force
both late source ports to1. Independent source/image carries and
the literal target4/16 borders are retained. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenLatePositivePorts

theorem phase12_five_six_phase14_positive_ports
    (J L M : List Nat)
    (hJHeads : J.headD 0=5 ∨ J.headD 0=6)
    (hJMap : AlignedPaddedState J (L++[4]) 0 1 0 9 2 0)
    (hJExact : paddedScan (aligned J 0 1) 1 0
      (8+exitCarry (aligned J 0 1).reverse 0) 2=L++[4])
    (hLMap : AlignedPaddedState L (M++[16]) 1 0 0
      (8+exitCarry L.reverse 0) 8 (exitCarry L.reverse 0))
    (hLExact : paddedScan (aligned L 1 0) 1 0
      (7+exitCarry L.reverse 0+exitCarry (aligned L 1 0).reverse 0) 8=M++[16])
    (hM : bounded M) :
    exitCarry L.reverse 0=1 ∧ exitCarry M.reverse 1=1 ∧
      10≤L.headD 0 ∧ L.headD 0≤13 ∧ 10≤M.headD 0 ∧ M.headD 0≤17 := by
  have hJNe : J≠[] := by
    intro hn
    rw [hn] at hJHeads
    change (0 : Nat)=5 ∨ (0 : Nat)=6 at hJHeads
    omega
  obtain ⟨j,T,hJWord⟩ : ∃ j T, J=j::T := by
    cases J with
    | nil => exact False.elim (hJNe rfl)
    | cons j T => exact ⟨j,T,rfl⟩
  have hj : j=5 ∨ j=6 := by
    simpa only [hJWord,List.headD_cons] using hJHeads
  have hT : bounded T := fun a ha => hJMap.source_bounded a
    (by rw [hJWord]; exact List.mem_cons_of_mem j ha)
  let s := exitCarry T.reverse 1
  have hs : s≤1 := exit_bound T.reverse 1 (by decide)
    (fun a ha => hT a (List.mem_reverse.mp ha))
  let g := j%10+(j+s)%10
  let G := aligned T (j/10) 1
  have hJForm : aligned J 0 1=g::G := by
    simp only [hJWord,aligned_cons,g,G,s,Nat.add_zero]
  have hG : bounded G := fun a ha => hJMap.image_bounded a
    (by rw [hJForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hJImage : exitCarry (aligned J 0 1).reverse 0=(g+u)/10 := by
    simp only [hJForm,List.reverse_cons,exit_append,exitCarry,u]
  have hFirstHead : (g+1)%10+(8+(g+u)/10)=2*j+s := by
    dsimp only [g]
    omega
  have hLFull : (2*j+s)::paddedScan G ((g+1)/10) 0 ((g+u)%10) 2=L++[4] := by
    rw [hJImage] at hJExact
    simpa only [hJForm,padded_scan_cons,u,hFirstHead] using hJExact
  have hlLow : 10≤2*j+s := by omega
  have hlHigh : 2*j+s≤13 := by omega
  obtain ⟨U,hLWord⟩ : ∃ U, L=(2*j+s)::U := by
    cases L with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hLFull
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons l U =>
      change (2*j+s)::paddedScan G ((g+1)/10) 0 ((g+u)%10) 2=
        l::(U++[4]) at hLFull
      have hl : 2*j+s=l := (List.cons.inj hLFull).1
      exact ⟨U,by rw [←hl]⟩
  have hU : bounded U := fun a ha => hLMap.source_bounded a
    (by rw [hLWord]; exact List.mem_cons_of_mem (2*j+s) ha)
  let r := exitCarry U.reverse 0
  have hr : r≤1 := exit_bound U.reverse 0 (by decide)
    (fun a ha => hU a (List.mem_reverse.mp ha))
  have hLReverse : exitCarry L.reverse 0=1 := by
    simp only [hLWord,List.reverse_cons,exit_append,exitCarry]
    change (2*j+s+r)/10=1
    omega
  let a := (2*j+s+1)%10+(2*j+s+r)%10
  let I := aligned U ((2*j+s+1)/10) 0
  have hLForm : aligned L 1 0=a::I := by
    simp only [hLWord,aligned_cons,a,I,r]
  have hI : bounded I := fun x hx => hLMap.image_bounded x
    (by rw [hLForm]; exact List.mem_cons_of_mem a hx)
  let v := exitCarry I.reverse 0
  have hv : v≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hLImage : exitCarry (aligned L 1 0).reverse 0=(a+v)/10 := by
    simp only [hLForm,List.reverse_cons,exit_append,exitCarry,v]
  have hMNe : M≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.length) hLExact
    rw [padded_scan_length,aligned_length] at hh
    simp only [hn,hLWord,List.length_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨m,V,hMWord⟩ : ∃ m V, M=m::V := by
    cases M with
    | nil => exact False.elim (hMNe rfl)
    | cons m V => exact ⟨m,V,rfl⟩
  have hMHead : (a+1)%10+(8+(a+v)/10)=m := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hLExact
    rw [hLReverse,hLImage,hLForm,padded_scan_cons] at hh
    simpa only [hMWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hMHeadBounds : 10≤m ∧ m≤17 := by
    dsimp only [a] at hMHead
    omega
  have hV : bounded V := fun x hx => hM x
    (by rw [hMWord]; exact List.mem_cons_of_mem m hx)
  let w := exitCarry V.reverse 1
  have hw : w≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hMReverse : exitCarry M.reverse 1=1 := by
    simp only [hMWord,List.reverse_cons,exit_append,exitCarry]
    change (m+w)/10=1
    omega
  exact ⟨hLReverse,hMReverse,
    by simpa only [hLWord,List.headD_cons] using hlLow,
    by simpa only [hLWord,List.headD_cons] using hlHigh,
    by simpa only [hMWord,List.headD_cons] using hMHeadBounds.1,
    by simpa only [hMWord,List.headD_cons] using hMHeadBounds.2⟩

#print axioms phase12_five_six_phase14_positive_ports
end B581U9SevenLatePositivePorts
end UniformCapLeftTailDynamics
