import P196.UniformCapLeftTailDynamics.RootEightAlignedLowZeroPositiveScanHead
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! The H0 branch of the existing coupled phase8/phase10 record has
phase8 source head10 or11. The original complete maps, source10 and
target16/10 borders remain explicit. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates BackwardResidualCarryCompatibility
open AlignedLowZeroPositiveScanHead B581Row107PhaseEightCarryBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroBranchHeadCut

theorem phase8_phase10_zero_branch_source_nine_impossible
    (F A U : List Nat)
    (hTMap : AlignedPaddedState (9::F) (A++[16]) 0 0 0 1 8 1)
    (hTExact : paddedScan (aligned (9::F) 0 0) 1 0
      (exitCarry (aligned (9::F) 0 0).reverse 0) 8=A++[16])
    (hAMap : AlignedPaddedState A (U++[10]) 0 1 1 1 4 0)
    (hAExact : paddedScan (aligned A 0 1) 0 1
      (1+exitCarry (aligned A 0 1).reverse 1) 4=U++[10])
    (hUHead : 4≤U.headD 0) : False := by
  have hF : bounded F := fun z hz => hTMap.source_bounded z
    (List.mem_cons_of_mem 9 hz)
  have hFBit : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun z hz => hF z (List.mem_reverse.mp hz))
  have hSource : (9+exitCarry F.reverse 0)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hTMap.source_reverse
  have hFReverse : exitCarry F.reverse 0=1 := by omega
  have hTForm : aligned (9::F) 0 0=9::aligned F 0 0 := by
    simp only [aligned_cons,hFReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hFImage : bounded (aligned F 0 0) := fun z hz => hTMap.image_bounded z
    (by rw [hTForm]; exact List.mem_cons_of_mem 9 hz)
  let u := exitCarry (aligned F 0 0).reverse 0
  have hu : u≤1 := exit_bound (aligned F 0 0).reverse 0 (by decide)
    (fun z hz => hFImage z (List.mem_reverse.mp hz))
  have hANe : A≠[] := by
    intro hn
    have hh := hAMap.source_reverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨a,C,hAWord⟩ : ∃ a C, A=a::C := by
    cases A with
    | nil => exact False.elim (hANe rfl)
    | cons a C => exact ⟨a,C,rfl⟩
  have hAHead : (9+u)/10=a := by
    have hh := congrArg (fun Y : List Nat => Y.headD 0) hTExact
    simpa only [hTForm,padded_scan_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,hAWord,List.cons_append,Nat.reduceAdd,
      Nat.reduceMod,Nat.zero_add,u] using hh
  have ha : a≤1 := by omega
  have hC : bounded C := fun z hz => hAMap.source_bounded z
    (by rw [hAWord]; exact List.mem_cons_of_mem a hz)
  let s := exitCarry C.reverse 1
  have hs : s≤1 := exit_bound C.reverse 1 (by decide)
    (fun z hz => hC z (List.mem_reverse.mp hz))
  let g := a%10+(a+s)%10
  let G := aligned C (a/10) 1
  have hAForm : aligned A 0 1=g::G := by
    simp only [hAWord,aligned_cons,Nat.add_zero,g,G,s]
  have hG : bounded G := fun z hz => hAMap.image_bounded z
    (by rw [hAForm]; exact List.mem_cons_of_mem g hz)
  let v := exitCarry G.reverse 1
  have hv : v≤1 := exit_bound G.reverse 1 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hUNe : U≠[] := by
    intro hn
    have hh := hUHead
    rw [hn] at hh
    change (4:Nat)≤0 at hh
    omega
  obtain ⟨w,D,hUWord⟩ : ∃ w D, U=w::D := by
    cases U with
    | nil => exact False.elim (hUNe rfl)
    | cons w D => exact ⟨w,D,rfl⟩
  have hw : 4≤w := by simpa only [hUWord,List.headD_cons] using hUHead
  have hUCell : g%10+(1+(g+v)/10)=w := by
    have hh := congrArg (fun Y : List Nat => Y.headD 0) hAExact
    simpa only [hAForm,padded_scan_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,hUWord,List.cons_append,Nat.add_zero,v] using hh
  have hGDef : g=a%10+(a+s)%10 := rfl
  have hValues : a=1 ∧ s=1 ∧ u=1 := by omega
  obtain ⟨hAValue,hS,hU⟩ := hValues
  have hCReverse : exitCarry C.reverse 1=1 := hS
  have hFImageReverse : exitCarry (aligned F 0 0).reverse 0=1 := hU
  have hFExact : paddedScan (aligned F 0 0) 1 0 0 8=C++[16] := by
    have hh := congrArg List.tail hTExact
    simpa only [hTForm,padded_scan_cons,List.tail_cons,hAWord,hAValue,
      List.cons_append,hFImageReverse,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hh
  have hUpper : (C++[16]).headD 0≤8 := by
    have hh := aligned_low_zero_double_positive_scan_head_le_eight F 8
      hF hFImage hFReverse hFImageReverse
    simpa only [hFExact] using hh
  have hLower : 9≤(C++[16]).headD 0 := by
    cases C with
    | nil => decide
    | cons c E =>
      have hE : bounded E := fun z hz => hC z (List.mem_cons_of_mem c hz)
      have hEBit : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
        (fun z hz => hE z (List.mem_reverse.mp hz))
      have hCarry : (c+exitCarry E.reverse 1)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hCReverse
      have hc : 9≤c := by omega
      simpa only [List.cons_append,List.headD_cons] using hc
  omega

theorem phase8_phase10_zero_branch_source_twelve_impossible
    (F A U : List Nat)
    (hTState : Terminal16State (12::(F++[10])) 2)
    (hTMap : AlignedPaddedState (12::F) (A++[16]) 0 0 0 1 8 1)
    (hTExact : paddedScan (aligned (12::F) 0 0) 1 0
      (exitCarry (aligned (12::F) 0 0).reverse 0) 8=A++[16])
    (hAMap : AlignedPaddedState A (U++[10]) 0 1 1 1 4 0)
    (hAExact : paddedScan (aligned A 0 1) 0 1
      (1+exitCarry (aligned A 0 1).reverse 1) 4=U++[10])
    (hUHead : 4≤U.headD 0) : False := by
  have hF : bounded F := fun z hz => hTMap.source_bounded z
    (List.mem_cons_of_mem 12 hz)
  let s := exitCarry F.reverse 0
  have hs : s≤1 := exit_bound F.reverse 0 (by decide)
    (fun z hz => hF z (List.mem_reverse.mp hz))
  let g := 2+(12+s)%10
  let G := aligned F 1 0
  have hTForm : aligned (12::F) 0 0=g::G := by
    simp only [aligned_cons,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,g,G,s]
  have hG : bounded G := fun z hz => hTMap.image_bounded z
    (by rw [hTForm]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hANe : A≠[] := by
    intro hn
    have hh := hAMap.source_reverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨a,C,hAWord⟩ : ∃ a C, A=a::C := by
    cases A with
    | nil => exact False.elim (hANe rfl)
    | cons a C => exact ⟨a,C,rfl⟩
  have hAHead : (g+1)%10+(g+u)/10=a := by
    have hh := congrArg (fun Y : List Nat => Y.headD 0) hTExact
    simpa only [hTForm,padded_scan_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,hAWord,List.cons_append,u] using hh
  have hGDef : g=2+(12+s)%10 := rfl
  have hAValue : a=5+s := by omega
  have hC : bounded C := fun z hz => hAMap.source_bounded z
    (by rw [hAWord]; exact List.mem_cons_of_mem a hz)
  let r := exitCarry C.reverse 1
  have hr : r≤1 := exit_bound C.reverse 1 (by decide)
    (fun z hz => hC z (List.mem_reverse.mp hz))
  let q := a%10+(a+r)%10
  let J := aligned C (a/10) 1
  have hAForm : aligned A 0 1=q::J := by
    simp only [hAWord,aligned_cons,Nat.add_zero,q,J,r]
  have hJ : bounded J := fun z hz => hAMap.image_bounded z
    (by rw [hAForm]; exact List.mem_cons_of_mem q hz)
  let v := exitCarry J.reverse 1
  have hv : v≤1 := exit_bound J.reverse 1 (by decide)
    (fun z hz => hJ z (List.mem_reverse.mp hz))
  have hUNe : U≠[] := by
    intro hn
    have hh := hUHead
    rw [hn] at hh
    change (4:Nat)≤0 at hh
    omega
  obtain ⟨w,D,hUWord⟩ : ∃ w D, U=w::D := by
    cases U with
    | nil => exact False.elim (hUNe rfl)
    | cons w D => exact ⟨w,D,rfl⟩
  have hw : 4≤w := by simpa only [hUWord,List.headD_cons] using hUHead
  have hUCell : q%10+(1+(q+v)/10)=w := by
    have hh := congrArg (fun Y : List Nat => Y.headD 0) hAExact
    simpa only [hAForm,padded_scan_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,hUWord,List.cons_append,Nat.add_zero,v] using hh
  have hQDef : q=a%10+(a+r)%10 := rfl
  have hFReverseZero : exitCarry F.reverse 0=1 := by
    change s=1
    omega
  have hMono := phase8_exit_mono F.reverse 0 1 (by decide)
  have hOneBit : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun z hz => hF z (List.mem_reverse.mp hz))
  have hFReverseOne : exitCarry F.reverse 1=1 := by omega
  have hPaddedReverse : exitCarry (F++[10]).reverse 1=1 :=
    (terminal_ten_reverse_one F).trans hFReverseOne
  have hPadded : bounded (F++[10]) := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hF z hz
    · have hzTen : z=10 := List.mem_singleton.mp hz
      subst z
      decide
  exact terminal16_excess_reverse_impossible (F++[10]) 2
    hTState hPadded hPaddedReverse

theorem phase8_phase10_zero_branch_source_head_cases
    (T A U : List Nat)
    (hTState : Terminal16State (T++[10]) 2)
    (hTMap : AlignedPaddedState T (A++[16]) 0 0 0 1 8 1)
    (hTExact : paddedScan (aligned T 0 0) 1 0
      (exitCarry (aligned T 0 0).reverse 0) 8=A++[16])
    (hAMap : AlignedPaddedState A (U++[10]) 0 1 1 1 4 0)
    (hAExact : paddedScan (aligned A 0 1) 0 1
      (1+exitCarry (aligned A 0 1).reverse 1) 4=U++[10])
    (hUHead : 4≤U.headD 0) :
    T.headD 0=10 ∨ T.headD 0=11 := by
  have hTNe : T≠[] := by
    intro hn
    have hh := hTMap.source_reverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨x,F,hTWord⟩ : ∃ x F, T=x::F := by
    cases T with
    | nil => exact False.elim (hTNe rfl)
    | cons x F => exact ⟨x,F,rfl⟩
  have hUpper : x≤12 := by
    have hh := (terminal16_head_bounds (T++[10]) 2 hTState).2
    simpa only [hTWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hF : bounded F := fun z hz => hTMap.source_bounded z
    (by rw [hTWord]; exact List.mem_cons_of_mem x hz)
  have hFBit : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun z hz => hF z (List.mem_reverse.mp hz))
  have hSource : (x+exitCarry F.reverse 0)/10=1 := by
    simpa only [hTWord,List.reverse_cons,exit_append,exitCarry] using hTMap.source_reverse
  have hNotNine : x≠9 := by
    intro hx
    exact phase8_phase10_zero_branch_source_nine_impossible F A U
      (by simpa only [hTWord,hx] using hTMap)
      (by simpa only [hTWord,hx] using hTExact) hAMap hAExact hUHead
  have hNotTwelve : x≠12 := by
    intro hx
    exact phase8_phase10_zero_branch_source_twelve_impossible F A U
      (by simpa only [hTWord,hx,List.cons_append] using hTState)
      (by simpa only [hTWord,hx] using hTMap)
      (by simpa only [hTWord,hx] using hTExact) hAMap hAExact hUHead
  have hCases : x=10 ∨ x=11 := by omega
  simpa only [hTWord,List.headD_cons] using hCases

#print axioms phase8_phase10_zero_branch_source_nine_impossible
#print axioms phase8_phase10_zero_branch_source_twelve_impossible
#print axioms phase8_phase10_zero_branch_source_head_cases
end B581Row107ZeroBranchHeadCut
end UniformCapLeftTailDynamics
