import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyFiveTwelveForced

/-! The actual phase61 head13/state3 branch cannot have reflected carry
one at its arbitrary tail. This uses the complete61--68 maps and the same
returning trace, including the phase65/67 residual collar.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseSixtyFiveTwelveForced
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseSixtyOneThirteenStateThree

private theorem state_three_high_image_bound
    (k t : Nat) (hk : k≤13) (ht : t≤1)
    (hq : (k+t)/10=1) :
    (k+1)%10+(k+t)%10≤8 := by
  omega

private theorem zero_image_head_nine
    (u q w : Nat) (hu : 7≤u) (hq : q≤1)
    (hSource : (u+q)/10=0)
    (hImage : ((u+1)%10+(u+q)%10+w)/10=0) : u=9 := by
  have hu9 : u≤9 := by omega
  by_cases hn : u=9
  · exact hn
  · have hu8 : u≤8 := by omega
    have hm1 : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (u+q)%10=u+q := Nat.mod_eq_of_lt (by omega)
    rw [hm1,hm2] at hImage
    omega

private theorem phase65_tail_eighteen_impossible
    (Q : Nat → List Nat) (A B T : List Nat)
    (h : SixtyFiveTwelveSixtyNineData Q A B)
    (hAWord : A=18::T) : False := by
  have hT : bounded T := fun x hx => h.bounded65_tail x
    (by rw [hAWord]; exact List.mem_cons_of_mem 18 hx)
  let a := exitCarry T.reverse 1
  have ha : a≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  let J := aligned T 1 1
  have hMod : (18+a)%10=8+a := by omega
  have hImage : aligned A 1 1=(17+a)::J := by
    rw [hAWord,aligned_cons]
    change ((18+1)%10+(18+a)%10)::J=(17+a)::J
    rw [hMod]
    congr 1
    omega
  have hJ : bounded J := fun x hx => h.bounded65_image x
    (by rw [hImage]; exact List.mem_cons_of_mem (17+a) hx)
  let j := exitCarry J.reverse 0
  have hj : j≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hImageReverse : exitCarry (aligned A 1 1).reverse 0=1 := by
    rw [hImage,List.reverse_cons,exit_append]
    change (17+a+j)/10=1
    omega
  obtain ⟨b,U,hBWord⟩ := List.exists_cons_of_ne_nil h.nonempty67_tail
  have hb : b=13+a := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.residual66
    rw [hImageReverse,hImage,padded_scan_cons] at hh
    simp only [hBWord,List.cons_append,List.headD_cons,
      Nat.add_zero,Nat.reduceAdd] at hh
    change (17+a)%10+6=b at hh
    omega
  have hBReverse : (b+exitCarry U.reverse 0)/10=0 := by
    simpa only [hBWord,List.reverse_cons,exit_append,exitCarry]
      using h.reverse67_tail
  omega

theorem phase61_thirteen_state_three_reverse_one_impossible
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (K : List Nat)
    (hWord : Q 61=13::K)
    (hState : Terminal16State (K++[10]) 3)
    (hReverse : exitCarry K.reverse 0=1) : False := by
  have hTrace := phase61_phase64_returning_trace Q h
  obtain ⟨A,B,hLater⟩ := phase64_phase68_forced_twelve Q h
  have hK : bounded K := fun x hx => hTrace.bounded61 x
    (by rw [hWord]; exact List.mem_cons_of_mem 13 hx)
  have hKne : K≠[] := by
    intro hn
    have hh := hReverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  let J := aligned K 1 0
  have word62 : Q 62=7::J := by
    simpa only [hWord,aligned_cons,hReverse,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J] using hTrace.full61
  have hJ : bounded J := fun x hx => hTrace.bounded62 x
    (by rw [word62]; exact List.mem_cons_of_mem 7 hx)
  let j := exitCarry J.reverse 0
  have hj : j≤1 := exit_bound J.reverse 0 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have h62Reverse : exitCarry (Q 62).reverse 0=0 := by
    rw [word62,List.reverse_cons,exit_append]
    change (7+j)/10=0
    omega
  have h63ne : Q 63≠[] := by
    intro hn
    have hh := congrArg List.length hTrace.full62
    simp only [padded_scan_length,word62,hn,List.length_cons,
      List.length_append,List.length_nil] at hh
    omega
  obtain ⟨b,R,h63Word⟩ := List.exists_cons_of_ne_nil h63ne
  have hb : b=9 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTrace.full62
    rw [h62Reverse,word62,padded_scan_cons] at hh
    simp only [h63Word,List.cons_append,List.headD_cons,
      Nat.reduceAdd,Nat.reduceMod] at hh
    omega
  have word63 : Q 63=9::R := by simpa only [hb] using h63Word
  have hR : bounded R := fun x hx => hTrace.bounded63 x
    (by rw [word63]; exact List.mem_cons_of_mem 9 hx)
  let q := exitCarry R.reverse 1
  have hq : q≤1 := exit_bound R.reverse 1 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hReverse63 : (9+q)/10=0 := by
    simpa only [word63,List.reverse_cons,exit_append,exitCarry,q]
      using hTrace.reverse63
  have hRReverse : exitCarry R.reverse 1=0 := by
    change q=0
    omega
  have hRne : R≠[] := by
    intro hn
    have hh := hRReverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  have hResidual62 : paddedScan J 0 0 (7+j) 8=R++[16] := by
    have hh := hTrace.full62
    rw [h62Reverse,word62,padded_scan_cons,word63] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan J 0 0 ((7+j)%10) 8=R++[16] at ht
    have hm : (7+j)%10=7+j := Nat.mod_eq_of_lt (by omega)
    simpa only [hm] using ht
  let I := aligned R 1 1
  have word64 : Q 64=9::I := by
    simpa only [word63,aligned_cons,hRReverse,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,I] using hTrace.full63
  have hI : bounded I := fun x hx => hTrace.bounded64 x
    (by rw [word64]; exact List.mem_cons_of_mem 9 hx)
  let w := exitCarry I.reverse 1
  have hw : w≤1 := exit_bound I.reverse 1 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have h64Reverse : exitCarry (Q 64).reverse 1=(9+w)/10 := by
    simp only [word64,List.reverse_cons,exit_append,exitCarry,w]
  have hImageZero : exitCarry I.reverse 1=0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hLater.full64
    rw [h64Reverse,word64,padded_scan_cons] at hh
    simp only [hLater.word65,List.cons_append,List.headD_cons,
      Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] at hh
    change w=0
    omega
  obtain ⟨k,T,hKWord⟩ := List.exists_cons_of_ne_nil hKne
  have hT : bounded T := fun x hx => hK x
    (by rw [hKWord]; exact List.mem_cons_of_mem k hx)
  let t := exitCarry T.reverse 0
  have ht : t≤1 := exit_bound T.reverse 0 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hKq : (k+t)/10=1 := by
    simpa only [hKWord,List.reverse_cons,exit_append,exitCarry,t] using hReverse
  have hk : k≤13 := by
    have hh := (terminal16_head_bounds (K++[10]) 3 hState).2
    simp only [hKWord,List.cons_append,List.headD_cons] at hh
    omega
  let g := (k+1)%10+(k+t)%10
  let H := aligned T ((k+1)/10) 0
  have hg : g≤8 := state_three_high_image_bound k t hk ht hKq
  have hJWord : J=g::H := by
    simp only [J,hKWord,aligned_cons,g,H,t]
  have hH : bounded H := fun x hx => hJ x
    (by rw [hJWord]; exact List.mem_cons_of_mem g hx)
  let z := exitCarry H.reverse 0
  have hz : z≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hJReverse : j=(g+z)/10 := by
    simp only [j,hJWord,List.reverse_cons,exit_append,exitCarry,z]
  have hJZero : j=0 := by omega
  obtain ⟨u,V,hRWord⟩ := List.exists_cons_of_ne_nil hRne
  have hV : bounded V := fun x hx => hR x
    (by rw [hRWord]; exact List.mem_cons_of_mem u hx)
  let v := exitCarry V.reverse 1
  have hv : v≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hRHead : u=g+7 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hResidual62
    rw [hJZero,hJWord,padded_scan_cons] at hh
    simp only [hRWord,List.cons_append,List.headD_cons,Nat.add_zero] at hh
    have hm : g%10=g := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hh
    omega
  have hRq : (u+v)/10=0 := by
    simpa only [hRWord,List.reverse_cons,exit_append,exitCarry,v] using hRReverse
  have hIq :
      ((u+1)%10+(u+v)%10+
        exitCarry (aligned V ((u+1)/10) 1).reverse 1)/10=0 := by
    simpa only [I,hRWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,v]
      using hImageZero
  have hu9 : u=9 := zero_image_head_nine u v
    (exitCarry (aligned V ((u+1)/10) 1).reverse 1)
    (by omega) hv hRq hIq
  have hVReverseZero : exitCarry V.reverse 1=0 := by
    change v=0
    omega
  have hIWord : I=9::aligned V 1 1 := by
    simp only [I,hRWord,hu9,aligned_cons,hVReverseZero,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add]
  have h64ReverseZero : exitCarry (Q 64).reverse 1=0 := by
    simp only [word64,List.reverse_cons,exit_append,hImageZero,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv]
  have hResidual64 : paddedScan I 0 1 9 4=A++[10] := by
    have hh := hLater.full64
    rw [h64ReverseZero,word64,padded_scan_cons,hLater.word65] at hh
    have ht := (List.cons.inj hh).2
    simpa only [hImageZero,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using ht
  obtain ⟨a,U,hAWord⟩ := List.exists_cons_of_ne_nil hLater.nonempty65_tail
  have ha18 : a=18 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hResidual64
    rw [hIWord,padded_scan_cons] at hh
    simp only [hAWord,List.cons_append,List.headD_cons,
      Nat.reduceAdd,Nat.reduceMod] at hh
    omega
  exact phase65_tail_eighteen_impossible Q A B U hLater
    (by simpa only [ha18] using hAWord)

#print axioms phase61_thirteen_state_three_reverse_one_impossible

theorem phase61_thirteen_state_three_reverse_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (K : List Nat)
    (hWord : Q 61=13::K)
    (hState : Terminal16State (K++[10]) 3) :
    exitCarry K.reverse 0=0 := by
  have hTrace := phase61_phase64_returning_trace Q h
  have hK : bounded K := fun x hx => hTrace.bounded61 x
    (by rw [hWord]; exact List.mem_cons_of_mem 13 hx)
  have hBit : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  by_cases hz : exitCarry K.reverse 0=0
  · exact hz
  · have ho : exitCarry K.reverse 0=1 := by omega
    exact False.elim
      (phase61_thirteen_state_three_reverse_one_impossible Q h K hWord hState ho)

#print axioms phase61_thirteen_state_three_reverse_zero

end PhaseSixtyOneThirteenStateThree
end UniformCapLeftTailDynamics
