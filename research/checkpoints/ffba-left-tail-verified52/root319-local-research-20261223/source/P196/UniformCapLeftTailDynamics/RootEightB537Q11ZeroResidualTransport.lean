import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroResidualSources

/-! Natural residual maps after the new B537 forced first cells.
The initial signed-minus-one cuts are not silently truncated to zero:
a genuine source/image step restores the displayed natural balance.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537Q11ZeroHeadScalar B537Q11ZeroResidualSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q11ZeroResidualTransport

theorem aligned_zero_pad_reverse_one_step
    (x y : Nat) (A Z : List Nat) (h j t : Nat)
    (hA : bounded A)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 h))
    (hh : h≤1) (hj : j≤1) (hx : x≤8) (hy : y≤8)
    (hReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 h).reverse j=1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 h) 0 j 0 t=y::Z) :
    AlignedPaddedState A Z 0 h j (y+1) t (exitCarry A.reverse h) := by
  let s := exitCarry A.reverse h
  have hs : s≤1 := exit_bound A.reverse h hh
    (fun a ha => hA a (List.mem_reverse.mp ha))
  let g := (x+1)%10+(x+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 h
  have hForward : (x+1)/10=0 := by omega
  have hForm :
      N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 h=g::G := by
    simpa only [g,G,s,hForward] using
      (N152CarrySeparation.NeutralRunInverse.aligned_cons x A 1 h)
  have hg : g≤18 := hImage g (by rw [hForm]; exact List.mem_cons_self)
  have hG : bounded G := by
    intro a ha
    apply hImage a
    rw [hForm]
    exact List.mem_cons_of_mem g ha
  let u := exitCarry G.reverse j
  have hu : u≤1 := exit_bound G.reverse j hj
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hR : (g+u)/10=1 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry,u] using hReverse
  have hCons :
      (g%10)::paddedScan G (g/10) j ((g+u)%10) t=y::Z := by
    simpa only [hForm,padded_scan_cons,Nat.add_zero,u] using hMap
  have hY : g%10=y := (List.cons.inj hCons).1
  have hGValue : g=y+10 := by omega
  have hInlet : g/10=1 := by omega
  have hPad : (g+u)%10=y+u := by omega
  have hCut : paddedScan G 1 j (y+u) t=Z := by
    simpa only [hInlet,hPad] using (List.cons.inj hCons).2
  refine
    { source_bounded := hA
      image_bounded := hG
      low_bit := by decide
      high_bit := hh
      reflected_bit := hj
      source_reverse := rfl
      source_reverse_bit := hs
      scan := ?_ }
  exact ⟨1,y+u,by decide,by omega,hCut⟩

abbrev B537ZeroResidualTailMaps (R C T E : List Nat) : Prop :=
  AlignedPaddedState R.tail (C.tail++[4]) 0 1 0
    (C.headD 0+1) 2 (exitCarry R.tail.reverse 1) ∧
  AlignedPaddedState C.tail (T.tail++[16]) 0 0 0
    (T.headD 0+1) 8 (exitCarry C.tail.reverse 0) ∧
  AlignedPaddedState T.tail E.tail 0 1 1
    (E.headD 0-5) 4 (exitCarry T.tail.reverse 1)

theorem b537_zero_three_map_tail_transport
    (R C T E : List Nat)
    (hR : bounded R) (hC : bounded C) (hT : bounded T)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 1 1))
    (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned C 1 0))
    (hJ : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hHr : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned R 1 1).reverse 0=1)
    (hKr : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned C 1 0).reverse 0=1)
    (hTr : exitCarry T.reverse 1=0)
    (h12 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned R 1 1) 0 0 0 2=C++[4])
    (h14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned C 1 0) 0 0 0 8=T++[16])
    (h16 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=E)
    (hHeads : B537ZeroResidualHeads R C T E) :
    B537ZeroResidualHeads R C T E ∧ B537ZeroResidualTailMaps R C T E := by
  obtain ⟨x,A,hRshape⟩ := List.exists_cons_of_ne_nil hHeads.1
  obtain ⟨y,D,hCshape⟩ := List.exists_cons_of_ne_nil hHeads.2.1
  obtain ⟨b,F,hTshape⟩ := List.exists_cons_of_ne_nil hHeads.2.2.1
  obtain ⟨e,V,hEshape⟩ := List.exists_cons_of_ne_nil hHeads.2.2.2.1
  subst R
  subst C
  subst T
  subst E
  have hA : bounded A := fun a ha => hR a (List.mem_cons_of_mem x ha)
  have hD : bounded D := fun d hd => hC d (List.mem_cons_of_mem y hd)
  have hF : bounded F := fun f hf => hT f (List.mem_cons_of_mem b hf)
  have hz : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun a ha => hF a (List.mem_reverse.mp ha))
  have hCase :
      B537ZeroThreeMapHeadCase x (exitCarry A.reverse 1) y (exitCarry D.reverse 0)
        b (exitCarry F.reverse 1) e
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (b::F) 1 1).reverse 1) := by
    simpa only [List.headD_cons,List.tail_cons] using hHeads.2.2.2.2
  have hBounds : x≤8 ∧ y≤8 ∧ b≤8 ∧ 6≤e ∧ e≤9 := by
    rcases hCase with hCase | hCase | hCase | hCase | hCase <;> omega
  have h12Tail := aligned_zero_pad_reverse_one_step
    x y A (D++[4]) 1 0 2 hA hH (by decide) (by decide) hBounds.1 hBounds.2.1 hHr
    (by simpa only [List.cons_append] using h12)
  have h14Tail := aligned_zero_pad_reverse_one_step
    y b D (F++[16]) 0 0 8 hD hK (by decide) (by decide) hBounds.2.1
      hBounds.2.2.1 hKr (by simpa only [List.cons_append] using h14)
  have hVne : V≠[] := by
    intro hn
    have hl := congrArg List.length h16
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
    simp only [hn,List.length_cons,List.length_nil] at hl
    omega
  have hState : AlignedPaddedState (b::F) (e::V) 1 1 1 5 4 0 :=
    { source_bounded := hT
      image_bounded := hJ
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hTr
      source_reverse_bit := by decide
      scan := ⟨0,5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (b::F) 1 1).reverse 1,
        by decide,by omega,h16⟩ }
  let d := e-5
  have hd0 : 1≤d := by dsimp [d]; omega
  have hd8 : d≤8 := by dsimp [d]; omega
  have heq : e=5+d := by dsimp [d]; omega
  have hNormal : AlignedPaddedState (b::F) ((5+d)::V) 1 1 1 5 4 0 := by
    simpa only [←heq] using hState
  obtain ⟨b0,F0,s0,k0,hShape,_,_,_,_,hNext⟩ :=
    aligned_padded_normal_step (b::F) V 1 1 1 5 4 0 d hNormal hVne hd0 hd8
  have hb0 : b=b0 := (List.cons.inj hShape).1
  have hF0 : F=F0 := (List.cons.inj hShape).2
  subst b0
  subst F0
  have hPort : s0=exitCarry F.reverse 1 := hNext.source_reverse.symm
  refine ⟨hHeads,h12Tail,h14Tail,?_⟩
  simpa only [List.tail_cons,List.headD_cons,d,hPort] using hNext

#print axioms aligned_zero_pad_reverse_one_step
#print axioms b537_zero_three_map_tail_transport
end B537Q11ZeroResidualTransport
end UniformCapLeftTailDynamics
