import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyOneFortyFiveComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Three exact cells of the complete phase44 terminal16 map.
The complete suffix H is arbitrary at entry. Its reverse carry nu and
the third-cell quotient v remain separate. The literal terminal16 map
excludes an empty residual and retains both terminal states.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyOneFortyFiveComplete PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseFortyFourFullCut

theorem phase44_u9_seven_three_cell_complete_cut
    (H J : List Nat) (mu : Nat)
    (hMu : mu≤1) (hH : bounded H) (hJ : bounded J)
    (hMap : phase44Prefix ([12,14+mu,18-9*mu]++H)=J++[16]) :
    let nu := exitCarry H.reverse 0
    let v := (18-9*mu+nu)/10
    let p := (18-9*mu+nu)%10
    ∃ T, J=[8,8+mu,13-8*mu+v]++T ∧
      T=J.drop 3 ∧ J.take 3=[8,8+mu,13-8*mu+v] ∧
      bounded ([12,14+mu,18-9*mu]++H) ∧
      bounded T ∧ T.length=H.length ∧
      nu≤1 ∧ v≤1 ∧ p≤9 ∧
      exitCarry ([12,14+mu,18-9*mu]++H).reverse 0=1 ∧
      p+10*v=18-9*mu+nu ∧
      paddedScan H 1 0 p 8=T++[16] ∧
      Terminal16State (J++[16,16]) 5 ∧
      Terminal16State (T++[16,16]) (19-9*mu-10*v) ∧
      (mu=0 → v=1 ∧ p=8+nu ∧ 13-8*mu+v=14) ∧
      (mu=1 → v=nu ∧ p=9*(1-nu) ∧ 13-8*mu+v=5+nu) ∧
      H≠[] ∧ T≠[] := by
  let b := 18-9*mu
  let nu := exitCarry H.reverse 0
  let v := (b+nu)/10
  let p := (b+nu)%10
  have hBLow : 9≤b := by dsimp [b]; omega
  have hBUpper : b≤18 := by dsimp [b]; omega
  have hNu : nu≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hV : v≤1 := by dsimp [v]; omega
  have hP : p≤9 := by dsimp [p]; omega
  have hCell : p+10*v=b+nu := by dsimp [p,v]; omega
  have hMuZero : mu=0 → v=1 ∧ p=8+nu ∧ 13-8*mu+v=14 := by
    intro hZero
    dsimp [v,p,b]
    omega
  have hMuOne : mu=1 → v=nu ∧ p=9*(1-nu) ∧ 13-8*mu+v=5+nu := by
    intro hOne
    dsimp [v,p,b]
    omega
  have hSource : bounded ([12,14+mu,b]++H) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · decide
      · omega
      · exact hBUpper
    · exact hH x hx

  have hReverseB : exitCarry (b::H).reverse 0=v := by
    simp only [List.reverse_cons,exit_append,exitCarry,v,nu]
  have hReverseFourteen : exitCarry ((14+mu)::b::H).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (14+mu+exitCarry (b::H).reverse 0)/10=1
    rw [hReverseB]
    omega
  have hReverseTwelve : exitCarry (12::(14+mu)::b::H).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (12+exitCarry ((14+mu)::b::H).reverse 0)/10=1
    simp only [hReverseFourteen,Nat.reduceAdd,Nat.reduceDiv]
  have hWholeReverse : exitCarry ([12,14+mu,b]++H).reverse 0=1 := by
    simpa only [List.cons_append,List.nil_append] using hReverseTwelve

  have hCut1 :
      paddedScan (12::(14+mu)::b::H) 1 0 5 8=
        8::paddedScan ((14+mu)::b::H) 1 0 3 8 := by
    simpa only [hReverseFourteen,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (padded_scan_cons 12 ((14+mu)::b::H) 1 0 5 8)
  have hFourteenDiv : (14+mu+1)/10=1 := by omega
  have hFourteenMod : (14+mu+1)%10=5+mu := by omega
  have hFourteenPad : (14+mu+v)%10=4+mu+v := by omega
  have hSecondHead : (5+mu)+3=8+mu := by omega
  have hCut2 :
      paddedScan ((14+mu)::b::H) 1 0 3 8=
        (8+mu)::paddedScan (b::H) 1 0 (4+mu+v) 8 := by
    simpa only [hReverseB,hFourteenDiv,hFourteenMod,hFourteenPad,hSecondHead] using
      (padded_scan_cons (14+mu) (b::H) 1 0 3 8)
  have hBDiv : (b+1)/10=1 := by omega
  have hThirdHead : (b+1)%10+(4+mu+v)=13-8*mu+v := by
    dsimp [b]
    omega
  have hCut3 :
      paddedScan (b::H) 1 0 (4+mu+v) 8=
        (13-8*mu+v)::paddedScan H 1 0 p 8 := by
    simpa only [hBDiv,hThirdHead,p,nu] using
      (padded_scan_cons b H 1 0 (4+mu+v) 8)

  have hMap0 :
      paddedScan ([12,14+mu,b]++H) 1 0
        (4+exitCarry ([12,14+mu,b]++H).reverse 0) 8=J++[16] := hMap
  have hExpanded :
      paddedScan ([12,14+mu,b]++H) 1 0
        (4+exitCarry ([12,14+mu,b]++H).reverse 0) 8=
        [8,8+mu,13-8*mu+v]++paddedScan H 1 0 p 8 := by
    change paddedScan (12::(14+mu)::b::H) 1 0
      (4+exitCarry (12::(14+mu)::b::H).reverse 0) 8=
      [8,8+mu,13-8*mu+v]++paddedScan H 1 0 p 8
    rw [hReverseTwelve]
    change paddedScan (12::(14+mu)::b::H) 1 0 5 8=
      [8,8+mu,13-8*mu+v]++paddedScan H 1 0 p 8
    simp only [hCut1,hCut2,hCut3,List.cons_append,List.nil_append]
  have hFull : [8,8+mu,13-8*mu+v]++paddedScan H 1 0 p 8=J++[16] :=
    hExpanded.symm.trans hMap0
  have hLengthFull := congrArg List.length hFull
  simp only [List.length_append,List.length_cons,List.length_nil,
    padded_scan_length,Nat.reduceAdd] at hLengthFull
  have hJThree : 3≤J.length := by omega
  have hTake : J.take 3=[8,8+mu,13-8*mu+v] := by
    have hh := congrArg (fun A : List Nat => A.take 3) hFull
    rw [List.take_append_of_le_length hJThree] at hh
    change [8,8+mu,13-8*mu+v]=J.take 3 at hh
    exact hh.symm
  let T := J.drop 3
  have hWord : J=[8,8+mu,13-8*mu+v]++T := by
    calc
      J=J.take 3++T := (List.take_append_drop 3 J).symm
      _=[8,8+mu,13-8*mu+v]++T :=
        congrArg (fun A : List Nat => A++T) hTake
  have hDrop : T=J.drop 3 := rfl
  have hT : bounded T := fun x hx => hJ x
    (by rw [hWord]; exact List.mem_append.mpr (Or.inr hx))
  have hFullTail :
      [8,8+mu,13-8*mu+v]++paddedScan H 1 0 p 8=
        [8,8+mu,13-8*mu+v]++(T++[16]) := by
    calc
      [8,8+mu,13-8*mu+v]++paddedScan H 1 0 p 8=J++[16] := hFull
      _=([8,8+mu,13-8*mu+v]++T)++[16] :=
        congrArg (fun A : List Nat => A++[16]) hWord
      _=[8,8+mu,13-8*mu+v]++(T++[16]) := List.append_assoc _ _ _
  have hTail : paddedScan H 1 0 p 8=T++[16] :=
    congrArg (fun A : List Nat => A.drop 3) hFullTail
  have hLength : T.length=H.length := by
    have hh := congrArg List.length hTail
    simp only [padded_scan_length,List.length_append,List.length_cons,
      List.length_nil] at hh
    omega

  have hWholeState : Terminal16State (J++[16,16]) 5 := by
    have hs := padded_terminal16_state ([12,14+mu,b]++H) (J++[16])
      1 0 (4+exitCarry ([12,14+mu,b]++H).reverse 0) 8 5
      hSource (by decide) (by decide) (by decide) (by omega) hMap0.symm
    simpa only [List.append_assoc,List.cons_append,List.nil_append,
      Nat.reduceAdd] using hs
  have hBalance : p+1=(19-9*mu-10*v)+nu := by
    dsimp [b] at hCell
    omega
  have hTailState : Terminal16State (T++[16,16]) (19-9*mu-10*v) := by
    have hs := padded_terminal16_state H (T++[16])
      1 0 p 8 (19-9*mu-10*v) hH (by decide) (by decide) (by decide)
      hBalance hTail.symm
    simpa only [List.append_assoc,List.cons_append,List.nil_append,
      Nat.reduceAdd] using hs

  have hHNe : H≠[] := by
    intro hHNil
    have hNuZero : nu=0 := by
      simp only [nu,hHNil,List.reverse_nil,exitCarry]
    have hZero : T.length=0 := by
      simpa only [hHNil,List.length_nil] using hLength
    have hTNil : T=[] := by
      cases T with
      | nil => rfl
      | cons x A =>
        simp only [List.length_cons] at hZero
        omega
    have hEnd : paddedScan [] 1 0 p 8=[]++[16] := by
      simpa only [hHNil,hTNil] using hTail
    have hh := congrArg (fun A : List Nat => A.headD 0) hEnd
    change (8+1)+p=16 at hh
    have hCases : mu=0 ∨ mu=1 := by omega
    rcases hCases with hZeroMu|hOneMu
    · have hs := hMuZero hZeroMu
      omega
    · have hs := hMuOne hOneMu
      omega
  have hTNe : T≠[] := by
    intro hTNil
    have hZero : H.length=0 := by
      simp only [hTNil,List.length_nil] at hLength
      omega
    have hHNil : H=[] := by
      cases H with
      | nil => rfl
      | cons x A =>
        simp only [List.length_cons] at hZero
        omega
    exact hHNe hHNil
  exact ⟨T,hWord,hDrop,hTake,hSource,hT,hLength,hNu,hV,hP,
    hWholeReverse,hCell,hTail,hWholeState,hTailState,hMuZero,hMuOne,hHNe,hTNe⟩

#print axioms phase44_u9_seven_three_cell_complete_cut
end B581U9SevenPhaseFortyFourFullCut
end UniformCapLeftTailDynamics
