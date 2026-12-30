import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoSourceSixExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveSmallHead
import P196.UniformCapLeftTailDynamics.RootEightAlignedLowOnePositiveReverseHead

/-! The old H0 branch cannot have following Q11 head8.
The phase8/10 upper bound and original phase12 lower bound concern the
same complete intermediate tail. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581PhaseTwoSourceSixExclusion B581Row107PhaseTwelveSmallHead
open B581Row107PhaseTwelveSmallHeadScalar AlignedLowOnePositiveReverseHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroEightExclusion

theorem phase12_source_eight_small_tail_impossible
    (D R : List Nat)
    (hUState : Terminal16State ((8::D)++[10,13]) 1)
    (hPhase12 : AlignedPaddedState (8::D) (R++[4]) 0 1 0 6 2 0)
    (hR : bounded R) (hRImage : bounded (aligned R 0 0))
    (hRState : Terminal16State (R++[4,10]) 6)
    (hRReverse : exitCarry R.reverse 0=1)
    (hRImageReverse : exitCarry (aligned R 0 0).reverse 0=1)
    (hDHead : (D++[10]).headD 0≤12) : False := by
  obtain ⟨x,E,hWord,hCases⟩ := complete_phase12_state_one_head_cases
    (8::D) R hUState hPhase12 hR hRImage hRState hRReverse hRImageReverse
  have hX : x=8 := (List.cons.inj hWord).1.symm
  have hE : E=D := (List.cons.inj hWord).2.symm
  have hSurvivor : PhaseTwelveSurvivingHeadCase 8
      (exitCarry D.reverse 1) (R.headD 0) := by
    simpa only [hX,hE] using hCases
  unfold PhaseTwelveSurvivingHeadCase at hSurvivor
  have hValues : exitCarry D.reverse 1=1 ∧ R.headD 0=14 := by omega
  obtain ⟨hDReverse,hRHead⟩ := hValues
  have hRNe : R≠[] := by
    intro hn
    have hh := hRReverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨r,A,hRWord⟩ : ∃ r A, R=r::A := by
    cases R with
    | nil => exact False.elim (hRNe rfl)
    | cons r A => exact ⟨r,A,rfl⟩
  have hr : r=14 := by simpa only [hRWord,List.headD_cons] using hRHead
  have hRShape : R=14::A := by simpa only [hr] using hRWord
  have hA : bounded A := fun z hz => hR z
    (by rw [hRShape]; exact List.mem_cons_of_mem 14 hz)
  let s := exitCarry A.reverse 0
  have hs : s≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  have hMod : (14+exitCarry A.reverse 0)%10=4+s := by
    change (14+s)%10=4+s
    omega
  have hAdd : 4+(4+s)=8+s := by omega
  have hRForm : aligned R 0 0=(8+s)::aligned A 1 0 := by
    simp only [hRShape,aligned_cons,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,hMod,hAdd]
  have hAImage : bounded (aligned A 1 0) := fun z hz => hRImage z
    (by rw [hRForm]; exact List.mem_cons_of_mem (8+s) hz)
  let v := exitCarry (aligned A 1 0).reverse 0
  have hv : v≤1 := exit_bound (aligned A 1 0).reverse 0 (by decide)
    (fun z hz => hAImage z (List.mem_reverse.mp hz))
  have hImageCell : (8+s+v)/10=1 := by
    simpa only [hRForm,List.reverse_cons,exit_append,exitCarry,v] using hRImageReverse
  have hTailValues : s=1 ∧ v=1 := by omega
  have hAReverse : exitCarry A.reverse 0=1 := hTailValues.1
  have hAImageReverse : exitCarry (aligned A 1 0).reverse 0=1 := hTailValues.2
  have hAHead := aligned_low_one_double_positive_head_lower A
    hA hAImage hAReverse hAImageReverse
  have hLower : 14≤(A++[4]).headD 0 := by
    cases A with
    | nil =>
      have hh := hAReverse
      simp only [List.reverse_nil,exitCarry] at hh
      omega
    | cons a C =>
      simpa only [List.cons_append,List.headD_cons] using hAHead
  have hD : bounded D := fun z hz => hPhase12.source_bounded z
    (List.mem_cons_of_mem 8 hz)
  have hUForm : aligned (8::D) 0 1=17::aligned D 0 1 := by
    simp only [aligned_cons,hDReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hDImage : bounded (aligned D 0 1) := fun z hz => hPhase12.image_bounded z
    (by rw [hUForm]; exact List.mem_cons_of_mem 17 hz)
  let u := exitCarry (aligned D 0 1).reverse 0
  have hu : u≤1 := exit_bound (aligned D 0 1).reverse 0 (by decide)
    (fun z hz => hDImage z (List.mem_reverse.mp hz))
  obtain ⟨i,p,hi,hBalance,hScan⟩ := hPhase12.scan
  have hForward : (17+i)/10=1 := by omega
  have hPad : (17+exitCarry (aligned D 0 1).reverse 0)%10=
      7+exitCarry (aligned D 0 1).reverse 0 := by
    change (17+u)%10=7+u
    omega
  have hDExact : paddedScan (aligned D 0 1) 1 0
      (7+exitCarry (aligned D 0 1).reverse 0) 2=A++[4] := by
    have hh := congrArg List.tail hScan
    simpa only [hUForm,padded_scan_cons,hRShape,List.cons_append,
      List.tail_cons,hForward,hPad] using hh
  have hUpper : (A++[4]).headD 0≤13 := by
    cases D with
    | nil =>
      have hh : (paddedScan (aligned ([] : List Nat) 0 1) 1 0
          (7+exitCarry (aligned ([] : List Nat) 0 1).reverse 0) 2).headD 0≤13 := by
        decide
      simpa only [hDExact] using hh
    | cons d F =>
      have hd : d≤12 := by
        simpa only [List.cons_append,List.headD_cons] using hDHead
      have hF : bounded F := fun z hz => hD z (List.mem_cons_of_mem d hz)
      let a := exitCarry F.reverse 1
      have ha : a≤1 := exit_bound F.reverse 1 (by decide)
        (fun z hz => hF z (List.mem_reverse.mp hz))
      have hSource : (d+a)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,a] using hDReverse
      let g := d%10+(d+a)%10
      let G := aligned F (d/10) 1
      have hForm : aligned (d::F) 0 1=g::G := by
        simp only [aligned_cons,Nat.add_zero,g,G,a]
      have hG : bounded G := fun z hz => hDImage z
        (by rw [hForm]; exact List.mem_cons_of_mem g hz)
      let w := exitCarry G.reverse 0
      have hw : w≤1 := exit_bound G.reverse 0 (by decide)
        (fun z hz => hG z (List.mem_reverse.mp hz))
      have hHead : (g+1)%10+(7+(g+w)/10)=(A++[4]).headD 0 := by
        have hh := congrArg (fun Y : List Nat => Y.headD 0) hDExact
        simpa only [hForm,padded_scan_cons,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry,w] using hh
      have hGDef : g=d%10+(d+a)%10 := rfl
      omega
  omega

theorem phase8_phase10_zero_eight_tail_head_le_twelve
    (T A D : List Nat)
    (hTState : Terminal16State (T++[10]) 2)
    (hTMap : AlignedPaddedState T (A++[16]) 0 0 0 1 8 1)
    (hTExact : paddedScan (aligned T 0 0) 1 0
      (exitCarry (aligned T 0 0).reverse 0) 8=A++[16])
    (hAState : Terminal16State (A++[16,16]) 1)
    (hAMap : AlignedPaddedState A (8::(D++[10])) 0 1 1 1 4 0)
    (hAExact : paddedScan (aligned A 0 1) 0 1
      (1+exitCarry (aligned A 0 1).reverse 1) 4=8::(D++[10])) :
    (D++[10]).headD 0≤12 := by
  obtain ⟨a,C,s,k,hAWord,ha,hs,hk,hACell,hCTail⟩ :=
    aligned_padded_normal_step A (D++[10]) 0 1 1 1 4 0 7
      hAMap (by simp) (by decide) (by decide)
  have hAValues : a=3 ∧ s=1 := by
    have hCases : (a=3 ∧ s=1) ∨ (a=8 ∧ s=0) := by omega
    rcases hCases with hGood | ⟨hEight,_⟩
    · exact hGood
    · have hTMapEight : AlignedPaddedState T (8::(C++[16])) 0 0 0 1 8 1 := by
        simpa only [hAWord,hEight,List.cons_append] using hTMap
      obtain ⟨t,F,r,j,hTWord,ht,hr,hj,hTCell,hFTail⟩ :=
        aligned_padded_normal_step T (C++[16]) 0 0 0 1 8 1 7
          hTMapEight (by simp) (by decide) (by decide)
      have hTUpper : t≤12 := by
        have hh := (terminal16_head_bounds (T++[10]) 2 hTState).2
        simpa only [hTWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
      omega
  obtain ⟨hAThree,hSOne⟩ := hAValues
  have hCMap : AlignedPaddedState C (D++[10]) 0 1 1 7 4 1 := by
    simpa only [hSOne] using hCTail
  have hCState : Terminal16State (C++[16,16]) 2 :=
    terminal16_normal_step (C++[16,16]) 1 3
      (by simpa only [hAWord,hAThree,List.cons_append] using hAState)
      (by decide) (by decide)
  have hTMapThree : AlignedPaddedState T (3::(C++[16])) 0 0 0 1 8 1 := by
    simpa only [hAWord,hAThree,List.cons_append] using hTMap
  obtain ⟨t,F,r,j,hTWord,ht,hr,hj,hTCell,hFTail⟩ :=
    aligned_padded_normal_step T (C++[16]) 0 0 0 1 8 1 2
      hTMapThree (by simp) (by decide) (by decide)
  have hTUpper : t≤12 := by
    have hh := (terminal16_head_bounds (T++[10]) 2 hTState).2
    simpa only [hTWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hTValues : t=11 ∧ r=0 := by omega
  obtain ⟨hTEleven,hRZero⟩ := hTValues
  have hFMap : AlignedPaddedState F (C++[16]) 1 0 0 2 8 0 := by
    simpa only [hRZero] using hFTail
  have hFState : Terminal16State (F++[10]) 9 :=
    terminal16_normal_step (F++[10]) 2 11
      (by simpa only [hTWord,hTEleven,List.cons_append] using hTState)
      (by decide) (by decide)
  have hTForm : aligned T 0 0=2::aligned F 1 0 := by
    simp only [hTWord,hTEleven,aligned_cons,hFMap.source_reverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hFImageBit : exitCarry (aligned F 1 0).reverse 0≤1 :=
    exit_bound (aligned F 1 0).reverse 0 (by decide)
      (fun z hz => hFMap.image_bounded z (List.mem_reverse.mp hz))
  have hFPad : (2+exitCarry (aligned F 1 0).reverse 0)%10=
      2+exitCarry (aligned F 1 0).reverse 0 := by omega
  have hFExact : paddedScan (aligned F 1 0) 0 0
      (2+exitCarry (aligned F 1 0).reverse 0) 8=C++[16] := by
    have hh := congrArg List.tail hTExact
    simpa only [hTForm,padded_scan_cons,hAWord,hAThree,List.cons_append,
      List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,hFPad] using hh
  have hAForm : aligned A 0 1=7::aligned C 0 1 := by
    simp only [hAWord,hAThree,aligned_cons,hCMap.source_reverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hCImageBit : exitCarry (aligned C 0 1).reverse 1≤1 :=
    exit_bound (aligned C 0 1).reverse 1 (by decide)
      (fun z hz => hCMap.image_bounded z (List.mem_reverse.mp hz))
  have hCPad : (7+exitCarry (aligned C 0 1).reverse 1)%10=
      7+exitCarry (aligned C 0 1).reverse 1 := by omega
  have hCExact : paddedScan (aligned C 0 1) 0 1
      (7+exitCarry (aligned C 0 1).reverse 1) 4=D++[10] := by
    have hh := congrArg List.tail hAExact
    simpa only [hAForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,hCPad] using hh
  have hCNe : C≠[] := by
    intro hn
    have hh := (terminal16_head_bounds (C++[16,16]) 2 hCState).2
    simp only [hn,List.nil_append,List.cons_append,List.headD_cons,Nat.reduceAdd] at hh
    omega
  obtain ⟨c,E,hCWord⟩ : ∃ c E, C=c::E := by
    cases C with
    | nil => exact False.elim (hCNe rfl)
    | cons c E => exact ⟨c,E,rfl⟩
  have hcUpper : c≤12 := by
    have hh := (terminal16_head_bounds (C++[16,16]) 2 hCState).2
    simpa only [hCWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hFExactCons : paddedScan (aligned F 1 0) 0 0
      (2+exitCarry (aligned F 1 0).reverse 0) 8=c::(E++[16]) := by
    simpa only [hCWord,List.cons_append] using hFExact
  have hLower := phase2_low_one_zero_reverse_head_bound F E 9 2 c
    (by decide) hFState hFMap.source_bounded hFMap.image_bounded
    hFMap.source_reverse hFExactCons
  have hcLower : 10≤c := by omega
  have hE : bounded E := fun z hz => hCMap.source_bounded z
    (by rw [hCWord]; exact List.mem_cons_of_mem c hz)
  let e := exitCarry E.reverse 1
  have he : e≤1 := exit_bound E.reverse 1 (by decide)
    (fun z hz => hE z (List.mem_reverse.mp hz))
  let g := c%10+(c+e)%10
  let G := aligned E (c/10) 1
  have hCForm : aligned C 0 1=g::G := by
    simp only [hCWord,aligned_cons,Nat.add_zero,g,G,e]
  have hG : bounded G := fun z hz => hCMap.image_bounded z
    (by rw [hCForm]; exact List.mem_cons_of_mem g hz)
  let v := exitCarry G.reverse 1
  have hv : v≤1 := exit_bound G.reverse 1 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hHead : g%10+(7+(g+v)/10)=(D++[10]).headD 0 := by
    have hh := congrArg (fun Y : List Nat => Y.headD 0) hCExact
    simpa only [hCForm,padded_scan_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,Nat.add_zero,v] using hh
  have hGDef : g=c%10+(c+e)%10 := rfl
  omega

theorem phase8_phase10_phase12_zero_eight_impossible
    (T A D R : List Nat)
    (hTState : Terminal16State (T++[10]) 2)
    (hTMap : AlignedPaddedState T (A++[16]) 0 0 0 1 8 1)
    (hTExact : paddedScan (aligned T 0 0) 1 0
      (exitCarry (aligned T 0 0).reverse 0) 8=A++[16])
    (hAState : Terminal16State (A++[16,16]) 1)
    (hAMap : AlignedPaddedState A (8::(D++[10])) 0 1 1 1 4 0)
    (hAExact : paddedScan (aligned A 0 1) 0 1
      (1+exitCarry (aligned A 0 1).reverse 1) 4=8::(D++[10]))
    (hUState : Terminal16State ((8::D)++[10,13]) 1)
    (hPhase12 : AlignedPaddedState (8::D) (R++[4]) 0 1 0 6 2 0)
    (hR : bounded R) (hRImage : bounded (aligned R 0 0))
    (hRState : Terminal16State (R++[4,10]) 6)
    (hRReverse : exitCarry R.reverse 0=1)
    (hRImageReverse : exitCarry (aligned R 0 0).reverse 0=1) : False := by
  have hUpper := phase8_phase10_zero_eight_tail_head_le_twelve T A D
    hTState hTMap hTExact hAState hAMap hAExact
  exact phase12_source_eight_small_tail_impossible D R hUState hPhase12
    hR hRImage hRState hRReverse hRImageReverse hUpper

#print axioms phase12_source_eight_small_tail_impossible
#print axioms phase8_phase10_zero_eight_tail_head_le_twelve
#print axioms phase8_phase10_phase12_zero_eight_impossible
end B581Row107ZeroEightExclusion
end UniformCapLeftTailDynamics
