import P196.UniformCapLeftTailDynamics.RootEightLowOneZeroSourceEqualHeadExclusion

/-! Exclude phase2 source14 in the retained original d10/e4
continuation, using the SAME phase4 target's reverse1=0 port.
The fixed9/image0 tail is discharged by the existing equal-head
supplier, without repeating its exceptional-cell argument.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates LowOneZeroSourceEqualHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseTwoFourteenZeroPhaseFourExclusion

theorem phase2_fourteen_phase4_zero_target_impossible
    (S R W : List Nat)
    (hS : bounded S)
    (hPImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (14::S) 1 0))
    (hPTerminal : Terminal16State ((14::S)++[10]) 9)
    (hPMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (14::S) 1 0) 0 0
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (14::S) 1 0).reverse 0) 8=
          R++[16])
    (hR : bounded R)
    (hRImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 1))
    (hRr : exitCarry R.reverse 1=1)
    (hRTerminal : Terminal16State R 4)
    (hRMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 1 1
      (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 1) 4=
        W++[10])
    (hWr : exitCarry W.reverse 1=0) : False := by
  have hWne : W≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hWr
  obtain ⟨w,W0,hWWord⟩ := List.exists_cons_of_ne_nil hWne
  have hWCell : (w+exitCarry W0.reverse 1)/10=0 := by
    simpa only [hWWord,List.reverse_cons,exit_append,exitCarry] using hWr
  have hWUpper : w≤9 := by omega
  have hRne : R≠[] := by
    intro hn
    have hBad : (16:Nat)≤14 := by
      simpa only [hn,List.nil_append,List.headD_cons,Nat.reduceAdd] using
        (terminal16_head_bounds R 4 hRTerminal).2
    omega
  obtain ⟨r,T,hRWord⟩ := List.exists_cons_of_ne_nil hRne
  have hT : bounded T := fun z hz => hR z
    (by rw [hRWord]; exact List.mem_cons_of_mem r hz)
  let v := exitCarry T.reverse 1
  have hv : v≤1 := exit_bound T.reverse 1 (by decide)
    (fun z hz => hT z (List.mem_reverse.mp hz))
  have hRPort : (r+v)/10=1 := by
    simpa only [hRWord,List.reverse_cons,exit_append,exitCarry,v] using hRr
  have hRLower : 9≤r := by omega
  let s := exitCarry S.reverse 0
  have hs : s≤1 := exit_bound S.reverse 0 (by decide)
    (fun z hz => hS z (List.mem_reverse.mp hz))
  let g := (14+1)%10+(14+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned S 1 0
  have hPAlign :
      N152CarrySeparation.NeutralRunInverse.aligned (14::S) 1 0=g::G := by
    simp only [aligned_cons,g,G,s,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hG : bounded G := fun z hz => hPImage z
    (by rw [hPAlign]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hPhase2Head : g%10+(4+(g+u)/10)=r := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hPMap
    rw [hPAlign,padded_scan_cons] at hh
    simpa only [Nat.add_zero,List.reverse_cons,exit_append,exitCarry,
      hRWord,List.cons_append,List.headD_cons,u] using hh
  have hPhase2Values : s=0 ∧ g=9 ∧ r=13+u := by
    dsimp only [g] at hPhase2Head ⊢
    omega
  let q := r%10+(r+v)%10
  let H := N152CarrySeparation.NeutralRunInverse.aligned T (r/10) 1
  have hRAlign : N152CarrySeparation.NeutralRunInverse.aligned R 0 1=q::H := by
    simp only [hRWord,aligned_cons,Nat.add_zero,q,H,v]
  have hH : bounded H := fun z hz => hRImage z
    (by rw [hRAlign]; exact List.mem_cons_of_mem q hz)
  let k := exitCarry H.reverse 1
  have hk : k≤1 := exit_bound H.reverse 1 (by decide)
    (fun z hz => hH z (List.mem_reverse.mp hz))
  have hPhase4Head : (q+1)%10+(2+(q+k)/10)=w := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hRMap
    rw [hRAlign,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,
      hWWord,List.cons_append,List.headD_cons,k] using hh
  have hRValues : r=13 ∧ v=0 ∧ u=0 := by
    have hCases : (r=13 ∧ v=0 ∧ u=0) ∨ (r=14 ∧ v=1 ∧ u=1) := by
      dsimp only [q] at hPhase4Head
      omega
    rcases hCases with hGood | ⟨hrFourteen,hvOne,huOne⟩
    · exact hGood
    · have hLiteral : Terminal16State (14::T) 4 := by
        simpa only [hRWord,hrFourteen] using hRTerminal
      have hTailPort : exitCarry T.reverse 1=1 := hvOne
      exact False.elim (terminal16_excess_reverse_impossible T 4
        hLiteral hT hTailPort)
  have hSr : exitCarry S.reverse 0=0 := hPhase2Values.1
  have hTr : exitCarry T.reverse 1=0 := hRValues.2.1
  have hImageZero : exitCarry G.reverse 0=0 := hRValues.2.2
  have hTail : paddedScan G 0 0 9 8=T++[16] := by
    have hh := congrArg List.tail hPMap
    simpa only [hPAlign,padded_scan_cons,Nat.add_zero,hPhase2Values.2.1,
      hImageZero,hRWord,List.cons_append,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  have hFourteen : Terminal16State (14::(S++[10])) 9 := by
    simpa only [List.cons_append] using hPTerminal
  have hSTerminal : Terminal16State (S++[10]) 5 :=
    terminal16_normal_step (S++[10]) 9 14 hFourteen (by decide) (by decide)
  have hSne : S≠[] := by
    intro hn
    have hLiteral : Terminal16State [10] 5 := by
      simpa only [hn,List.nil_append] using hSTerminal
    have hEmpty : Terminal16State ([] : List Nat) 5 :=
      terminal16_normal_step [] 5 10 hLiteral (by decide) (by decide)
    have hBad : (16:Nat)≤15 := by
      simpa only [List.nil_append,List.headD_cons,Nat.reduceAdd] using
        (terminal16_head_bounds [] 5 hEmpty).2
    omega
  obtain ⟨x,U,hSWord⟩ := List.exists_cons_of_ne_nil hSne
  have hTne : T≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hTr
  obtain ⟨t,V,hTWord⟩ := List.exists_cons_of_ne_nil hTne
  have hTargetPort : (t+exitCarry V.reverse 1)/10=0 := by
    simpa only [hTWord,List.reverse_cons,exit_append,exitCarry] using hTr
  have htUpper : t≤9 := by omega
  let c := (x+1)%10+(x+exitCarry U.reverse 0)%10
  let I := N152CarrySeparation.NeutralRunInverse.aligned U ((x+1)/10) 0
  have hSAlign : G=c::I := by
    simp only [G,hSWord,aligned_cons,c,I]
  have hTargetHead : c%10+9=t := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hTail
    rw [hSAlign,padded_scan_cons] at hh
    simpa only [Nat.add_zero,hTWord,List.cons_append,List.headD_cons] using hh
  have htNine : t=9 := by omega
  have hEqual : paddedScan G 0 0 (9+exitCarry G.reverse 0) 8=
      9::(V++[16]) := by
    simpa only [hImageZero,Nat.add_zero,hTWord,htNine,List.cons_append] using hTail
  exact low_one_zero_source_equal_head_impossible S (V++[16]) 0 0 9 8
    (by decide) (by decide) (by decide) hS hG hSr hEqual

#print axioms phase2_fourteen_phase4_zero_target_impossible
end B537PhaseTwoFourteenZeroPhaseFourExclusion
end UniformCapLeftTailDynamics
