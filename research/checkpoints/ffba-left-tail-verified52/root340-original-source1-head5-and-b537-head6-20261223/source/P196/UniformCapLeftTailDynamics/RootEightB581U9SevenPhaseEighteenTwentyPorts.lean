import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Continue the original s=m=1 phase16 branch through its SAME
phase18 and phase20 maps. The phase20 aligned9 crossing retains both
image-port alternatives. Complete suffix maps and borders4/16 remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseEighteenTwentyPorts

def SevenPhaseTwentyHeadCases (t e v y : Nat) : Prop :=
  (t=0 ∧ y=12+e) ∨
  (t=1 ∧ e=0 ∧ y=4+v) ∨
  (t=1 ∧ e=1 ∧ y=6)

theorem phase18_seven_phase20_complete_port_cut
    (N P R : List Nat)
    (h18 : AlignedPaddedState (7::N) (P++[4]) 1 1 0 7 2 0)
    (h18Exact : paddedScan (aligned (7::N) 1 1) 0 0
      (7+exitCarry (aligned (7::N) 1 1).reverse 0) 2=P++[4])
    (h20 : AlignedPaddedState P (R++[16]) 1 0 0
      (4+exitCarry P.reverse 0) 8 (exitCarry P.reverse 0))
    (h20Exact : paddedScan (aligned P 1 0) 1 0
      (3+exitCarry P.reverse 0+exitCarry (aligned P 1 0).reverse 0) 8=R++[16])
    (hR : bounded R) :
    ∃ T U y,
      P=(13+exitCarry N.reverse 1)::T ∧ R=y::U ∧
      bounded T ∧ bounded (aligned T 1 0) ∧ bounded U ∧
      exitCarry N.reverse 1≤1 ∧ exitCarry T.reverse 0≤1 ∧
      exitCarry (aligned T 1 0).reverse 0≤1 ∧
      exitCarry P.reverse 0=1 ∧
      exitCarry R.reverse 1+exitCarry N.reverse 1=1 ∧
      SevenPhaseTwentyHeadCases (exitCarry N.reverse 1)
        (exitCarry T.reverse 0) (exitCarry (aligned T 1 0).reverse 0) y ∧
      AlignedPaddedState N (T++[4]) 0 1 0
        (6+exitCarry N.reverse 1) 2 (exitCarry N.reverse 1) ∧
      paddedScan (aligned N 0 1) 1 0
        (5+exitCarry N.reverse 1+exitCarry (aligned N 0 1).reverse 0) 2=T++[4] ∧
      paddedScan (aligned T 1 0)
        ((7+2*exitCarry N.reverse 1+exitCarry T.reverse 0+1)/10) 0
        ((7+2*exitCarry N.reverse 1+exitCarry T.reverse 0+
          exitCarry (aligned T 1 0).reverse 0)%10) 8=U++[16] := by
  have hN : bounded N := fun a ha => h18.source_bounded a
    (List.mem_cons_of_mem 7 ha)
  let t := exitCarry N.reverse 1
  have ht : t≤1 := exit_bound N.reverse 1 (by decide)
    (fun a ha => hN a (List.mem_reverse.mp ha))
  let G := aligned N 0 1
  have h18Head : (7+1)%10+(7+t)%10=15+t := by omega
  have h18Form : aligned (7::N) 1 1=(15+t)::G := by
    rw [aligned_cons]
    simpa only [Nat.reduceAdd,Nat.reduceDiv,G,t] using
      congrArg (fun a : Nat => a::G) h18Head
  have hG : bounded G := fun a ha => h18.image_bounded a
    (by rw [h18Form]; exact List.mem_cons_of_mem (15+t) ha)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have h18Image : exitCarry (aligned (7::N) 1 1).reverse 0=1 := by
    simp only [h18Form,List.reverse_cons,exit_append,exitCarry]
    change (15+t+u)/10=1
    omega
  have hPHead : (15+t+0)%10+(7+1)=13+t := by omega
  have hPForward : (15+t+0)/10=1 := by omega
  have hPPad : (15+t+exitCarry G.reverse 0)%10=5+t+u := by
    change (15+t+u)%10=5+t+u
    omega
  have hPFull : (13+t)::paddedScan G 1 0 (5+t+u) 2=P++[4] := by
    rw [h18Image] at h18Exact
    simpa only [h18Form,padded_scan_cons,hPHead,hPForward,hPPad] using h18Exact
  obtain ⟨T,hPWord,hNExact⟩ :
      ∃ T, P=(13+t)::T ∧ paddedScan G 1 0 (5+t+u) 2=T++[4] := by
    cases P with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hPFull
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons p T =>
      change (13+t)::paddedScan G 1 0 (5+t+u) 2=p::(T++[4]) at hPFull
      have hp : 13+t=p := (List.cons.inj hPFull).1
      exact ⟨T,by rw [←hp],(List.cons.inj hPFull).2⟩
  have hT : bounded T := fun a ha => h20.source_bounded a
    (by rw [hPWord]; exact List.mem_cons_of_mem (13+t) ha)
  let e := exitCarry T.reverse 0
  have he : e≤1 := exit_bound T.reverse 0 (by decide)
    (fun a ha => hT a (List.mem_reverse.mp ha))
  have hPReverse : exitCarry P.reverse 0=1 := by
    simp only [hPWord,List.reverse_cons,exit_append,exitCarry]
    change (13+t+e)/10=1
    omega
  let g := 7+2*t+e
  let I := aligned T 1 0
  have hPAlignHead : (13+t+1)%10+(13+t+e)%10=g := by
    dsimp only [g]
    omega
  have hPLow : (13+t+1)/10=1 := by omega
  have hPForm : aligned P 1 0=g::I := by
    rw [hPWord,aligned_cons]
    change ((13+t+1)%10+(13+t+e)%10)::
      aligned T ((13+t+1)/10) 0=g::I
    rw [hPAlignHead,hPLow]
  have hI : bounded I := fun a ha => h20.image_bounded a
    (by rw [hPForm]; exact List.mem_cons_of_mem g ha)
  let v := exitCarry I.reverse 0
  have hv : v≤1 := exit_bound I.reverse 0 (by decide)
    (fun a ha => hI a (List.mem_reverse.mp ha))
  have h20Image : exitCarry (aligned P 1 0).reverse 0=(g+v)/10 := by
    simp only [hPForm,List.reverse_cons,exit_append,exitCarry,v]
  have hRNe : R≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.length) h20Exact
    rw [padded_scan_length,aligned_length] at hh
    simp only [hn,hPWord,List.length_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨y,U,hRWord⟩ : ∃ y U, R=y::U := by
    cases R with
    | nil => exact False.elim (hRNe rfl)
    | cons y U => exact ⟨y,U,rfl⟩
  have hU : bounded U := fun a ha => hR a
    (by rw [hRWord]; exact List.mem_cons_of_mem y ha)
  have hRHead : (g+1)%10+(4+(g+v)/10)=y := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h20Exact
    rw [hPReverse,h20Image,hPForm,padded_scan_cons] at hh
    simpa only [hRWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hTExact : paddedScan I ((g+1)/10) 0 ((g+v)%10) 8=U++[16] := by
    have hh := congrArg List.tail h20Exact
    rw [hPForm,padded_scan_cons] at hh
    simpa only [hRWord,List.cons_append,List.tail_cons,v] using hh
  have hCases : SevenPhaseTwentyHeadCases t e v y := by
    unfold SevenPhaseTwentyHeadCases
    dsimp only [g] at hRHead
    omega
  let w := exitCarry U.reverse 1
  have hw : w≤1 := exit_bound U.reverse 1 (by decide)
    (fun a ha => hU a (List.mem_reverse.mp ha))
  have hComplement : exitCarry R.reverse 1+t=1 := by
    simp only [hRWord,List.reverse_cons,exit_append,exitCarry]
    change (y+w)/10+t=1
    unfold SevenPhaseTwentyHeadCases at hCases
    omega
  have hNFrame : AlignedPaddedState N (T++[4]) 0 1 0 (6+t) 2 t :=
    { source_bounded := hN
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := ht
      scan := ⟨1,5+t+u,by decide,by dsimp only [G,u]; omega,hNExact⟩ }
  exact ⟨T,U,y,hPWord,hRWord,hT,hI,hU,ht,he,hv,hPReverse,hComplement,
    hCases,hNFrame,hNExact,hTExact⟩

#print axioms phase18_seven_phase20_complete_port_cut
end B581U9SevenPhaseEighteenTwentyPorts
end UniformCapLeftTailDynamics
