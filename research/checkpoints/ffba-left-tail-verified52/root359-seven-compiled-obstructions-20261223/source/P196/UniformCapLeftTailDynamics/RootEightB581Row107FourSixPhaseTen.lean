import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! The Q9D head4 branch, followed by Q11 heads6,7, forces the next
Q11 head9 through its complete phase10 map. Literal [16,16] and [10]
boundaries and the actual reflected1 ports are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107FourSixPhaseTen

private theorem phase10_state_three_scalar
    (x s v y : Nat) (hx : x≤13) (hs : s≤1) (hv : v≤1) (hy : 9≤y)
    (hReverse : (x+s)/10=1)
    (hHead : ((x+1)%10+(x+s)%10)%10+
      (2+((x+1)%10+(x+s)%10+v)/10)=y) :
    x=13 ∧ y=9+s := by
  omega

private theorem phase10_state_eight_scalar
    (x s v y : Nat) (hx : 8≤x+1) (hs : s≤1) (hv : v≤1) (hy : 9≤y)
    (hReverse : (x+s)/10=0)
    (hHead : ((x+1)%10+(x+s)%10+1)%10+
      (1+((x+1)%10+(x+s)%10+v)/10)=y) :
    x=7 ∧ s=0 := by
  omega

theorem phase10_state_three_positive_next_nine
    (G J : List Nat)
    (hState : Terminal16State (G++[16,16]) 3)
    (hMap : AlignedPaddedState G (J++[10]) 1 1 1 2 4 1)
    (hExact : paddedScan (aligned G 1 1) 0 1
      (2+exitCarry (aligned G 1 1).reverse 1) 4=J++[10])
    (hJ : bounded J) (hJReverse : exitCarry J.reverse 1=1)
    (hJne : J≠[]) :
    J=9::J.tail := by
  cases J with
  | nil => exact False.elim (hJne rfl)
  | cons y L =>
    have hL : bounded L := fun z hz => hJ z (List.mem_cons_of_mem y hz)
    have hLBit : exitCarry L.reverse 1≤1 :=
      exit_bound L.reverse 1 (by decide)
        (fun z hz => hL z (List.mem_reverse.mp hz))
    have hJCell : (y+exitCarry L.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hJReverse
    have hy : 9≤y := by omega
    cases G with
    | nil =>
      have hh := congrArg List.length hExact
      simp only [padded_scan_length,aligned_length,List.length_nil,
        List.length_cons,List.length_append] at hh
      omega
    | cons x D =>
      have hD : bounded D := fun z hz =>
        hMap.source_bounded z (List.mem_cons_of_mem x hz)
      let s := exitCarry D.reverse 1
      have hs : s≤1 := exit_bound D.reverse 1 (by decide)
        (fun z hz => hD z (List.mem_reverse.mp hz))
      have hSourceCell : (x+s)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,s]
          using hMap.source_reverse
      let g := (x+1)%10+(x+s)%10
      let E := aligned D ((x+1)/10) 1
      have hImage : aligned (x::D) 1 1=g::E := by
        simp only [aligned_cons,g,E,s]
      have hE : bounded E := fun z hz => hMap.image_bounded z
        (by rw [hImage]; exact List.mem_cons_of_mem g hz)
      let v := exitCarry E.reverse 1
      have hv : v≤1 := exit_bound E.reverse 1 (by decide)
        (fun z hz => hE z (List.mem_reverse.mp hz))
      have hx : x≤13 := by
        have hh := (terminal16_head_bounds ((x::D)++[16,16]) 3 hState).2
        simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
      have hHead : g%10+(2+(g+v)/10)=y := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hExact
        simpa only [hImage,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,List.cons_append,List.headD_cons,Nat.add_zero,v] using hh
      obtain ⟨hxThirteen,hyValue⟩ :=
        phase10_state_three_scalar x s v y hx hs hv hy hSourceCell
          (by simpa only [g] using hHead)
      have hsZero : s=0 := by
        by_contra hNotZero
        have hsOne : s=1 := by omega
        have hTail : bounded (D++[16,16]) := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hD z hz
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
            rcases hz with rfl | rfl <;> decide
        have hExcess : Terminal16State ((3+10)::(D++[16,16])) 3 := by
          simpa only [hxThirteen,List.cons_append,Nat.reduceAdd] using hState
        have hTailReverse : exitCarry (D++[16,16]).reverse 1=1 :=
          (terminal_sixteen_sixteen_reverse_one D).trans hsOne
        exact terminal16_excess_reverse_impossible (D++[16,16]) 3
          hExcess hTail hTailReverse
      have hyNine : y=9 := by omega
      simp only [hyNine,List.tail_cons]

theorem phase10_state_eight_zero_positive_impossible
    (G J : List Nat)
    (hState : Terminal16State (G++[16,16]) 8)
    (hMap : AlignedPaddedState G (J++[10]) 1 1 1 2 4 0)
    (hExact : paddedScan (aligned G 1 1) 1 1
      (1+exitCarry (aligned G 1 1).reverse 1) 4=J++[10])
    (hJ : bounded J) (hJReverse : exitCarry J.reverse 1=1)
    (hJne : J≠[]) :
    False := by
  cases J with
  | nil => exact hJne rfl
  | cons y L =>
    have hL : bounded L := fun z hz => hJ z (List.mem_cons_of_mem y hz)
    have hLBit : exitCarry L.reverse 1≤1 :=
      exit_bound L.reverse 1 (by decide)
        (fun z hz => hL z (List.mem_reverse.mp hz))
    have hJCell : (y+exitCarry L.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hJReverse
    have hy : 9≤y := by omega
    cases G with
    | nil =>
      have hh : (1:Nat)=0 := by
        simpa only [List.reverse_nil,exitCarry] using hMap.source_reverse
      omega
    | cons x D =>
      have hD : bounded D := fun z hz =>
        hMap.source_bounded z (List.mem_cons_of_mem x hz)
      let s := exitCarry D.reverse 1
      have hs : s≤1 := exit_bound D.reverse 1 (by decide)
        (fun z hz => hD z (List.mem_reverse.mp hz))
      have hSourceCell : (x+s)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,s]
          using hMap.source_reverse
      let g := (x+1)%10+(x+s)%10
      let E := aligned D ((x+1)/10) 1
      have hImage : aligned (x::D) 1 1=g::E := by
        simp only [aligned_cons,g,E,s]
      have hE : bounded E := fun z hz => hMap.image_bounded z
        (by rw [hImage]; exact List.mem_cons_of_mem g hz)
      let v := exitCarry E.reverse 1
      have hv : v≤1 := exit_bound E.reverse 1 (by decide)
        (fun z hz => hE z (List.mem_reverse.mp hz))
      have hx : 8≤x+1 := by
        have hh := (terminal16_head_bounds ((x::D)++[16,16]) 8 hState).1
        simpa only [List.cons_append,List.headD_cons] using hh
      have hHead : (g+1)%10+(1+(g+v)/10)=y := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hExact
        simpa only [hImage,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,List.cons_append,List.headD_cons,v] using hh
      obtain ⟨hxSeven,hsZero⟩ :=
        phase10_state_eight_scalar x s v y hx hs hv hy hSourceCell
          (by simpa only [g] using hHead)
      have hDeficit : Terminal16State ((8-1)::(D++[16,16])) 8 := by
        simpa only [hxSeven,List.cons_append,Nat.reduceSub] using hState
      have hTailReverse : exitCarry (D++[16,16]).reverse 1=0 :=
        (terminal_sixteen_sixteen_reverse_one D).trans hsZero
      exact terminal16_deficit_reverse_zero_impossible (D++[16,16]) 8
        (by decide) hDeficit hTailReverse

theorem phase10_state_five_six_seven_positive_next_nine
    (A J : List Nat)
    (hState : Terminal16State (A++[16,16]) 5)
    (hMap : AlignedPaddedState A ((6::7::J)++[10]) 0 1 1 1 4 1)
    (hJ : bounded J) (hJReverse : exitCarry J.reverse 1=1)
    (hJne : J≠[]) :
    J=9::J.tail := by
  have hJPad : J++[10]≠[] := by
    intro hn
    have hh := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hFirst : AlignedPaddedState A (6::(7::(J++[10]))) 0 1 1 1 4 1 := by
    simpa only [List.cons_append] using hMap
  obtain ⟨a,E,s,k,hAword,ha,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step A (7::(J++[10])) 0 1 1 1 4 1 5
      hFirst (by intro hn; cases hn) (by decide) (by decide)
  have haUpper : a≤15 := by
    have hh := (terminal16_head_bounds (A++[16,16]) 5 hState).2
    simpa only [hAword,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have haTwelve : a=12 := by omega
  have hsOne : s=1 := by omega
  have hEState : Terminal16State (E++[16,16]) 7 :=
    terminal16_normal_step (E++[16,16]) 5 12
      (by simpa only [hAword,haTwelve,List.cons_append] using hState)
      (by decide) (by decide)
  have hEMap : AlignedPaddedState E (7::(J++[10])) 1 1 1 5 4 1 := by
    simpa only [hsOne] using hNext
  obtain ⟨e,G,s2,k2,hEword,he,hs2,hk2,hCell2,hNextG⟩ :=
    aligned_padded_normal_step E (J++[10]) 1 1 1 5 4 1 2
      hEMap hJPad (by decide) (by decide)
  have hCases : (e=10 ∧ s2=1) ∨ (e=15 ∧ s2=0) := by omega
  rcases hCases with ⟨heTen,hs2One⟩ | ⟨heFifteen,hs2Zero⟩
  · have hGMap : AlignedPaddedState G (J++[10]) 1 1 1 2 4 1 := by
      simpa only [hs2One] using hNextG
    have hGState : Terminal16State (G++[16,16]) 3 :=
      terminal16_normal_step (G++[16,16]) 7 10
        (by simpa only [hEword,heTen,List.cons_append] using hEState)
        (by decide) (by decide)
    have hImage : aligned E 1 1=2::aligned G 1 1 := by
      simp only [hEword,heTen,aligned_cons,hGMap.source_reverse,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry (aligned G 1 1).reverse 1≤1 :=
      exit_bound _ 1 (by decide)
        (fun z hz => hGMap.image_bounded z (List.mem_reverse.mp hz))
    obtain ⟨i,p,hi,hBalance,hScan⟩ := hEMap.scan
    have hDiv : (2+i)/10=0 := by omega
    have hMod : (2+exitCarry (aligned G 1 1).reverse 1)%10=
        2+exitCarry (aligned G 1 1).reverse 1 := by omega
    have hExact : paddedScan (aligned G 1 1) 0 1
        (2+exitCarry (aligned G 1 1).reverse 1) 4=J++[10] := by
      have hh := congrArg List.tail hScan
      simpa only [hImage,padded_scan_cons,List.tail_cons,hDiv,hMod] using hh
    exact phase10_state_three_positive_next_nine G J
      hGState hGMap hExact hJ hJReverse hJne
  · have hGMap : AlignedPaddedState G (J++[10]) 1 1 1 2 4 0 := by
      simpa only [hs2Zero] using hNextG
    have hGState : Terminal16State (G++[16,16]) 8 :=
      terminal16_normal_step (G++[16,16]) 7 15
        (by simpa only [hEword,heFifteen,List.cons_append] using hEState)
        (by decide) (by decide)
    have hImage : aligned E 1 1=11::aligned G 1 1 := by
      simp only [hEword,heFifteen,aligned_cons,hGMap.source_reverse,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry (aligned G 1 1).reverse 1≤1 :=
      exit_bound _ 1 (by decide)
        (fun z hz => hGMap.image_bounded z (List.mem_reverse.mp hz))
    obtain ⟨i,p,hi,hBalance,hScan⟩ := hEMap.scan
    have hDiv : (11+i)/10=1 := by omega
    have hMod : (11+exitCarry (aligned G 1 1).reverse 1)%10=
        1+exitCarry (aligned G 1 1).reverse 1 := by omega
    have hExact : paddedScan (aligned G 1 1) 1 1
        (1+exitCarry (aligned G 1 1).reverse 1) 4=J++[10] := by
      have hh := congrArg List.tail hScan
      simpa only [hImage,padded_scan_cons,List.tail_cons,hDiv,hMod] using hh
    exact False.elim (phase10_state_eight_zero_positive_impossible G J
      hGState hGMap hExact hJ hJReverse hJne)

#print axioms phase10_state_three_scalar
#print axioms phase10_state_eight_scalar
#print axioms phase10_state_three_positive_next_nine
#print axioms phase10_state_eight_zero_positive_impossible
#print axioms phase10_state_five_six_seven_positive_next_nine
end B581Row107FourSixPhaseTen
end UniformCapLeftTailDynamics
