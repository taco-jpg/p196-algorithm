import P196.UniformCapLeftTailDynamics.RootEightB537SecondThreePhaseSixEight
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! The complete continuation after the existing phase8 source8 cut.
The following physical source coefficient is9 or14. Its SAME remaining
source has reverse0=1, while its own aligned image has reverse0=0.
The [4] physical border and [10] terminal border remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open BackwardResidualCarryCompatibility B537SecondThreePhaseSixEight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseEightThreeFourteenSevenContinuation

def PhaseEightThreeFourteenSevenResidual (X R : List Nat) : Prop :=
  ∃ y A, X=8::y::A ∧ (y=9 ∨ y=14) ∧
    bounded A ∧ bounded (aligned A (y/10) 0) ∧
    exitCarry A.reverse 0=1 ∧
    exitCarry (aligned A (y/10) 0).reverse 0=0 ∧
    Terminal16State (A++[10]) (y-5) ∧
    AlignedPaddedState A R (y/10) 0 0 10 8 1 ∧
    paddedScan (aligned A (y/10) 0) 1 0 9 8=R

def PhaseEightThreeFourteenSevenPhysicalResidual (P R : List Nat) : Prop :=
  ∃ y A, P=8::y::A ∧ (y=9 ∨ y=14) ∧ P.drop 2=A ∧
    A≠[] ∧ bounded A ∧ bounded (A++[4]) ∧
    bounded (aligned (A++[4]) (y/10) 0) ∧
    exitCarry A.reverse 0=1 ∧ exitCarry (A++[4]).reverse 0=1 ∧
    exitCarry (aligned (A++[4]) (y/10) 0).reverse 0=0 ∧
    Terminal16State ((A++[4])++[10]) (y-5) ∧
    AlignedPaddedState (A++[4]) R (y/10) 0 0 10 8 1 ∧
    paddedScan (aligned (A++[4]) (y/10) 0) 1 0 9 8=R

theorem phase8_three_fourteen_seven_complete_cut
    (X R : List Nat) (hX : bounded X)
    (hImage : bounded (aligned X 0 0))
    (hReverse : exitCarry X.reverse 0=0)
    (hTerminal : Terminal16State (X++[10]) 3)
    (hMap : paddedScan (aligned X 0 0) 0 0
      (6+exitCarry (aligned X 0 0).reverse 0) 8=14::7::R) :
    PhaseEightThreeFourteenSevenResidual X R := by
  obtain ⟨Y,hXWord⟩ :=
    phase8_three_fourteen_seven_source_eight X R
      hX hImage hReverse hTerminal hMap
  have hY : bounded Y := fun z hz => hX z
    (by rw [hXWord]; exact List.mem_cons_of_mem 8 hz)
  let s := exitCarry Y.reverse 0
  have hs : s≤1 := exit_bound Y.reverse 0 (by decide)
    (fun z hz => hY z (List.mem_reverse.mp hz))
  let g := 8+(8+s)%10
  let G := aligned Y 0 0
  have hAlign : aligned X 0 0=g::G := by
    simp only [hXWord,aligned_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,g,G,s]
  have hG : bounded G := fun z hz => hImage z
    (by rw [hAlign]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hHead : g%10+(6+(g+u)/10)=14 := by
    simpa only [hAlign,padded_scan_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,Nat.add_zero,u] using
      congrArg (fun S : List Nat => S.headD 0) hMap
  have hGValue : g=8+(8+s)%10 := rfl
  have hsOne : s=1 := by omega
  have hg17 : g=17 := by omega
  have hAlign17 : aligned X 0 0=17::G := by
    simpa only [hg17] using hAlign
  have hWhole : exitCarry (17::G).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    change (17+u)/10=1
    omega
  have hMod : (17+u)%10=7+u := by omega
  have hFull : 14::paddedScan G 1 0 (7+u) 8=14::7::R := by
    have hh := hMap
    rw [hAlign17,hWhole] at hh
    simpa only [padded_scan_cons,u,hMod,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hh
  have hCut : paddedScan G 1 0 (7+u) 8=7::R :=
    (List.cons.inj hFull).2
  have hEightState : Terminal16State (8::(Y++[10])) 3 := by
    simpa only [hXWord,List.cons_append] using hTerminal
  have hYState : Terminal16State (Y++[10]) 5 :=
    terminal16_normal_step (Y++[10]) 3 8 hEightState (by decide) (by decide)
  cases hYWord : Y with
  | nil =>
      have hBad : (0 : Nat)=1 := by
        simpa only [s,hYWord,List.reverse_nil,exitCarry] using hsOne
      omega
  | cons y A =>
      have hy : y≤18 := hY y (by rw [hYWord]; exact List.mem_cons_self)
      have hA : bounded A := fun z hz => hY z
        (by rw [hYWord]; exact List.mem_cons_of_mem y hz)
      let v := exitCarry A.reverse 0
      have hv : v≤1 := exit_bound A.reverse 0 (by decide)
        (fun z hz => hA z (List.mem_reverse.mp hz))
      have hSource : (y+v)/10=1 := by
        simpa only [s,hYWord,List.reverse_cons,exit_append,exitCarry,v] using hsOne
      let a := y%10+(y+v)%10
      let B := aligned A (y/10) 0
      have hAlignY : G=a::B := by
        simp only [G,hYWord,aligned_cons,Nat.add_zero,a,B,v]
      have ha : a≤18 := hG a (by rw [hAlignY]; exact List.mem_cons_self)
      have hB : bounded B := fun z hz => hG z
        (by rw [hAlignY]; exact List.mem_cons_of_mem a hz)
      let w := exitCarry B.reverse 0
      have hw : w≤1 := exit_bound B.reverse 0 (by decide)
        (fun z hz => hB z (List.mem_reverse.mp hz))
      have hCons : paddedScan (a::B) 1 0
          (7+exitCarry (a::B).reverse 0) 8=7::R := by
        simpa only [u,hAlignY] using hCut
      have hHeadY : (a+1)%10+(7+(a+w)/10)=7 := by
        simpa only [padded_scan_cons,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry,w] using
          congrArg (fun S : List Nat => S.headD 0) hCons
      have haNine : a=9 := by omega
      have hwZero : w=0 := by omega
      have hAValue : a=y%10+(y+v)%10 := rfl
      have hyCases : y=9 ∨ y=14 := by omega
      have hvOne : v=1 := by omega
      have hAReverse : exitCarry A.reverse 0=1 := by
        simpa only [v] using hvOne
      have hBReverse : exitCarry B.reverse 0=0 := by
        simpa only [w] using hwZero
      have hFullY : 7::paddedScan B 1 0 9 8=7::R := by
        simpa only [haNine,List.reverse_cons,exit_append,exitCarry,
          hBReverse,padded_scan_cons,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,Nat.add_zero] using hCons
      have hRest : paddedScan B 1 0 9 8=R := (List.cons.inj hFullY).2
      have hYConsState : Terminal16State (y::(A++[10])) 5 := by
        simpa only [hYWord,List.cons_append] using hYState
      have hAState : Terminal16State (A++[10]) (y-5) :=
        terminal16_normal_step (A++[10]) 5 y hYConsState (by omega) (by omega)
      have hFrame : AlignedPaddedState A R (y/10) 0 0 10 8 1 :=
        { source_bounded := hA
          image_bounded := hB
          low_bit := by omega
          high_bit := by decide
          reflected_bit := by decide
          source_reverse := hAReverse
          source_reverse_bit := by decide
          scan := ⟨1,9,by decide,by
            change 9+1=10+exitCarry B.reverse 0
            omega,hRest⟩ }
      refine ⟨y,A,?_,hyCases,hA,hB,hAReverse,hBReverse,hAState,hFrame,hRest⟩
      simpa only [hYWord] using hXWord

theorem phase8_three_fourteen_seven_physical_complete_cut
    (P R : List Nat) (hP : bounded (P++[4]))
    (hImage : bounded (aligned (P++[4]) 0 0))
    (hReverse : exitCarry (P++[4]).reverse 0=0)
    (hTerminal : Terminal16State ((P++[4])++[10]) 3)
    (hMap : paddedScan (aligned (P++[4]) 0 0) 0 0
      (6+exitCarry (aligned (P++[4]) 0 0).reverse 0) 8=14::7::R) :
    PhaseEightThreeFourteenSevenPhysicalResidual P R := by
  obtain ⟨y,T,hWord,hyCases,hT,hTImage,hTReverse,hTImageReverse,
      hTState,hFrame,hRest⟩ :=
    phase8_three_fourteen_seven_complete_cut (P++[4]) R
      hP hImage hReverse hTerminal hMap
  have hPhysical : ∃ A, P=8::y::A ∧ T=A++[4] := by
    cases P with
    | nil =>
        have hBad : (4 : Nat)=8 := by
          simpa only [List.nil_append,List.headD_cons] using
            congrArg (fun S : List Nat => S.headD 0) hWord
        omega
    | cons p D =>
        have hCons : p::(D++[4])=8::y::T := by
          simpa only [List.cons_append] using hWord
        have hp : p=8 := (List.cons.inj hCons).1
        have hDWord : D++[4]=y::T := (List.cons.inj hCons).2
        subst p
        cases D with
        | nil =>
            have hBad : (4 : Nat)=y := by
              simpa only [List.nil_append,List.headD_cons] using
                congrArg (fun S : List Nat => S.headD 0) hDWord
            omega
        | cons d A =>
            have hNext : d::(A++[4])=y::T := by
              simpa only [List.cons_append] using hDWord
            have hd : d=y := (List.cons.inj hNext).1
            have hTail : A++[4]=T := (List.cons.inj hNext).2
            subst d
            exact ⟨A,rfl,hTail.symm⟩
  obtain ⟨A,hPWord,hTWord⟩ := hPhysical
  have hExtendedBound : bounded (A++[4]) := by
    simpa only [hTWord] using hT
  have hABound : bounded A := fun z hz =>
    hExtendedBound z (List.mem_append.mpr (Or.inl hz))
  have hExtendedReverse : exitCarry (A++[4]).reverse 0=1 := by
    simpa only [hTWord] using hTReverse
  have hAReverse : exitCarry A.reverse 0=1 :=
    (terminal_four_reverse_ports A).1.symm.trans hExtendedReverse
  have hANe : A≠[] := by
    intro hNil
    have hBad : (0 : Nat)=1 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hAReverse
    omega
  refine ⟨y,A,hPWord,hyCases,?_,hANe,hABound,hExtendedBound,?_,
    hAReverse,hExtendedReverse,?_,?_,?_,?_⟩
  · simp only [hPWord,List.drop_succ_cons,List.drop_zero]
  · simpa only [hTWord] using hTImage
  · simpa only [hTWord] using hTImageReverse
  · simpa only [hTWord] using hTState
  · simpa only [hTWord] using hFrame
  · simpa only [hTWord] using hRest

#print axioms phase8_three_fourteen_seven_complete_cut
#print axioms phase8_three_fourteen_seven_physical_complete_cut
end B537PhaseEightThreeFourteenSevenContinuation
end UniformCapLeftTailDynamics
