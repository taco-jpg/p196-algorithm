import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyHeadExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Five exact cells of the complete phase40 terminal10 map.
The complete source suffix H may be empty. Its reflected inlet stays one,
and the t=9 crossing keeps the reflected carry w distinct from t/10.
Both terminal states retain the literal [10,13] border. No natural state
after the fifth cell is assumed. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyHeadExclusion PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseFortyFullCut

theorem phase40_u9_seven_five_cell_complete_cut
    (H J : List Nat) (sigma c a : Nat)
    (hSigma : sigma≤1) (hC : c≤1)
    (hSource : bounded ([2,14,1,9+2*sigma+c,a]++H))
    (hJ : bounded J)
    (hMap : phase40Prefix ([2,14,1,9+2*sigma+c,a]++H)=J++[10]) :
    let t := 9+2*sigma+c
    let u := exitCarry H.reverse 1
    let v := (a+u)/10
    let w := (t+v)/10
    let ell := t/10
    let f := (a+ell)/10
    let p := (a+u)%10
    let d := t%10+1+w
    let e := (a+ell)%10+(t+v)%10
    ∃ T, J=[10,7,6,d,e]++T ∧
      T=J.drop 5 ∧ J.take 5=[10,7,6,d,e] ∧
      bounded H ∧ bounded T ∧ T.length=H.length ∧
      u≤1 ∧ v≤1 ∧ w≤1 ∧ ell≤1 ∧ f≤1 ∧ p≤9 ∧
      exitCarry ([2,14,1,t,a]++H).reverse 1=0 ∧
      p+10*v=a+u ∧ (a+ell)%10+10*f=a+ell ∧
      paddedScan (t::a::H) 0 1 (1+w) 4=(d::e::T)++[10] ∧
      paddedScan H f 1 p 4=T++[10] ∧
      Terminal16State (J++[10,13]) 8 ∧
      Terminal16State ((d::e::T)++[10,13]) 1 ∧
      (H=[] → T=[] ∧ p+f=6) := by
  let t := 9+2*sigma+c
  let u := exitCarry H.reverse 1
  let v := (a+u)/10
  let w := (t+v)/10
  let ell := t/10
  let f := (a+ell)/10
  let p := (a+u)%10
  let d := t%10+1+w
  let e := (a+ell)%10+(t+v)%10
  have hSource0 : bounded ([2,14,1,t,a]++H) := hSource
  have hH : bounded H := fun x hx =>
    hSource0 x (List.mem_append.mpr (Or.inr hx))
  have ha : a≤18 := hSource0 a
    (List.mem_append.mpr (Or.inl
      (List.mem_cons_of_mem 2 (List.mem_cons_of_mem 14
        (List.mem_cons_of_mem 1 (List.mem_cons_of_mem t List.mem_cons_self))))))
  have hTLow : 9≤t := by dsimp [t]; omega
  have hTUpper : t≤12 := by dsimp [t]; omega
  have hu : u≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hv : v≤1 := by dsimp [v]; omega
  have hw : w≤1 := by dsimp [w]; omega
  have hEll : ell≤1 := by dsimp [ell]; omega
  have hf : f≤1 := by dsimp [f]; omega
  have hp : p≤9 := by dsimp [p]; omega
  have hReflectedCell : p+10*v=a+u := by dsimp [p,v]; omega
  have hForwardCell : (a+ell)%10+10*f=a+ell := by dsimp [f]; omega

  have hReverseA : exitCarry (a::H).reverse 1=v := by
    simp only [List.reverse_cons,exit_append,exitCarry,v,u]
  have hReverseT : exitCarry (t::a::H).reverse 1=w := by
    rw [List.reverse_cons,exit_append]
    change (t+exitCarry (a::H).reverse 1)/10=w
    simp only [hReverseA,w]
  have hReverseOne : exitCarry (1::t::a::H).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (1+exitCarry (t::a::H).reverse 1)/10=0
    rw [hReverseT]
    omega
  have hReverseFourteen : exitCarry (14::1::t::a::H).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (14+exitCarry (1::t::a::H).reverse 1)/10=1
    simp only [hReverseOne,Nat.reduceAdd,Nat.reduceDiv]
  have hReverseTwo : exitCarry (2::14::1::t::a::H).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (2+exitCarry (14::1::t::a::H).reverse 1)/10=0
    simp only [hReverseFourteen,Nat.reduceAdd,Nat.reduceDiv]
  have hWholeReverse : exitCarry ([2,14,1,t,a]++H).reverse 1=0 := by
    simpa only [List.cons_append,List.nil_append] using hReverseTwo

  have hCut1 :
      paddedScan (2::14::1::t::a::H) 1 1 7 4=
        10::paddedScan (14::1::t::a::H) 0 1 3 4 := by
    simpa only [hReverseFourteen,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (padded_scan_cons 2 (14::1::t::a::H) 1 1 7 4)
  have hCut2 :
      paddedScan (14::1::t::a::H) 0 1 3 4=
        7::paddedScan (1::t::a::H) 1 1 4 4 := by
    simpa only [hReverseOne,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (padded_scan_cons 14 (1::t::a::H) 0 1 3 4)
  have hThirdPad : (1+w)%10=1+w := by omega
  have hCut3 :
      paddedScan (1::t::a::H) 1 1 4 4=
        6::paddedScan (t::a::H) 0 1 (1+w) 4 := by
    simpa only [hReverseT,hThirdPad,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (padded_scan_cons 1 (t::a::H) 1 1 4 4)
  have hFourthHead : t%10+(1+w)=d := by dsimp [d]; omega
  have hCut4 :
      paddedScan (t::a::H) 0 1 (1+w) 4=
        d::paddedScan (a::H) ell 1 ((t+v)%10) 4 := by
    simpa only [Nat.add_zero,hReverseA,hFourthHead,ell] using
      (padded_scan_cons t (a::H) 0 1 (1+w) 4)
  have hCut5 :
      paddedScan (a::H) ell 1 ((t+v)%10) 4=
        e::paddedScan H f 1 p 4 := by
    simpa only [e,f,p,u] using
      (padded_scan_cons a H ell 1 ((t+v)%10) 4)

  have hMap0 :
      paddedScan ([2,14,1,t,a]++H) 1 1
        (7+exitCarry ([2,14,1,t,a]++H).reverse 1) 4=J++[10] := hMap
  have hExpanded :
      paddedScan ([2,14,1,t,a]++H) 1 1
        (7+exitCarry ([2,14,1,t,a]++H).reverse 1) 4=
        [10,7,6,d,e]++paddedScan H f 1 p 4 := by
    change paddedScan (2::14::1::t::a::H) 1 1
      (7+exitCarry (2::14::1::t::a::H).reverse 1) 4=
      [10,7,6,d,e]++paddedScan H f 1 p 4
    rw [hReverseTwo]
    change paddedScan (2::14::1::t::a::H) 1 1 7 4=
      [10,7,6,d,e]++paddedScan H f 1 p 4
    simp only [hCut1,hCut2,hCut3,hCut4,hCut5,
      List.cons_append,List.nil_append]
  have hFull : [10,7,6,d,e]++paddedScan H f 1 p 4=J++[10] :=
    hExpanded.symm.trans hMap0
  have hLengthFull := congrArg List.length hFull
  simp only [List.length_append,List.length_cons,List.length_nil,
    padded_scan_length,Nat.reduceAdd] at hLengthFull
  have hJFive : 5≤J.length := by omega
  have hTake : J.take 5=[10,7,6,d,e] := by
    have hh := congrArg (fun A : List Nat => A.take 5) hFull
    rw [List.take_append_of_le_length hJFive] at hh
    change [10,7,6,d,e]=J.take 5 at hh
    exact hh.symm
  let T := J.drop 5
  have hWord : J=[10,7,6,d,e]++T := by
    calc
      J=J.take 5++T := (List.take_append_drop 5 J).symm
      _=[10,7,6,d,e]++T := congrArg (fun A : List Nat => A++T) hTake
  have hDrop : T=J.drop 5 := rfl
  have hT : bounded T := fun x hx => hJ x
    (by rw [hWord]; exact List.mem_append.mpr (Or.inr hx))
  have hFullTail :
      [10,7,6,d,e]++paddedScan H f 1 p 4=[10,7,6,d,e]++(T++[10]) := by
    calc
      [10,7,6,d,e]++paddedScan H f 1 p 4=J++[10] := hFull
      _=([10,7,6,d,e]++T)++[10] :=
        congrArg (fun A : List Nat => A++[10]) hWord
      _=[10,7,6,d,e]++(T++[10]) := List.append_assoc _ _ _
  have hTail : paddedScan H f 1 p 4=T++[10] :=
    congrArg (fun A : List Nat => A.drop 5) hFullTail
  have hLength : T.length=H.length := by
    have hh := congrArg List.length hTail
    simp only [padded_scan_length,List.length_append,List.length_cons,
      List.length_nil] at hh
    omega
  have hThree :
      paddedScan (t::a::H) 0 1 (1+w) 4=(d::e::T)++[10] := by
    simp only [hCut4,hCut5,hTail,List.cons_append]

  have hWholeState : Terminal16State (J++[10,13]) 8 := by
    have hs := padded_terminal16_state ([2,14,1,t,a]++H) (J++[10])
      1 1 (7+exitCarry ([2,14,1,t,a]++H).reverse 1) 4 8
      hSource0 (by decide) (by decide) (by decide) (by omega) hMap0.symm
    simpa only [List.append_assoc,List.cons_append,List.nil_append,
      Nat.reduceAdd] using hs
  have hAfterSource : bounded (t::a::H) := fun x hx =>
    hSource0 x (List.mem_cons_of_mem 2
      (List.mem_cons_of_mem 14 (List.mem_cons_of_mem 1 hx)))
  have hAfterState : Terminal16State ((d::e::T)++[10,13]) 1 := by
    have hs := padded_terminal16_state (t::a::H) ((d::e::T)++[10])
      0 1 (1+w) 4 1 hAfterSource (by decide) (by decide) (by decide)
      (by simp only [hReverseT,Nat.add_zero]) hThree.symm
    simpa only [List.append_assoc,List.cons_append,List.nil_append,
      Nat.reduceAdd] using hs
  have hNil : H=[] → T=[] ∧ p+f=6 := by
    intro hHNil
    have hZero : T.length=0 := by
      simpa only [hHNil,List.length_nil] using hLength
    have hTNil : T=[] := by
      cases T with
      | nil => rfl
      | cons x A =>
        simp only [List.length_cons] at hZero
        omega
    have hEnd : paddedScan [] f 1 p 4=[]++[10] := by
      simpa only [hHNil,hTNil] using hTail
    have hh := congrArg (fun A : List Nat => A.headD 0) hEnd
    change (4+f)+p=10 at hh
    exact ⟨hTNil,by omega⟩
  exact ⟨T,hWord,hDrop,hTake,hH,hT,hLength,hu,hv,hw,hEll,hf,hp,
    hWholeReverse,hReflectedCell,hForwardCell,hThree,hTail,
    hWholeState,hAfterState,hNil⟩

#print axioms phase40_u9_seven_five_cell_complete_cut
end B581U9SevenPhaseFortyFullCut
end UniformCapLeftTailDynamics
