import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyOneFifteenSixteenCut
import P196.UniformCapLeftTailDynamics.RootEightB581DLowElevenZeroPortFollowing
import P196.UniformCapLeftTailDynamics.RootEightB581DLowSevenCompleteLate

/-! The low phase35 second-cell11 arm, joined to the SAME earlier and later
complete records. Its following zero port is explicit; no phase43 source11
guard is added. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DPhaseThirtyOneFifteenSixteenCut
open B581DPhaseThirtyEightFortyFourSourcePartition
open B581DLowElevenZeroPortFollowing B581DLowSevenCompleteLate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DLowElevenZeroCompleteCoupling

private theorem word_of_nonzero_head (X : List Nat) (k : Nat)
    (hk : k≠0) (h : X.headD 0=k) : X=k::X.tail := by
  cases X with
  | nil =>
    have hh : (0 : Nat)=k := by simpa only [List.headD_nil] using h
    exact False.elim (hk hh.symm)
  | cons x A =>
    have hh : x=k := by simpa only [List.headD_cons] using h
    exact congrArg (fun y : Nat => y::A) hh

structure LowElevenZeroCompleteData
    (W V P Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : FifteenSixteenSourceData W V P Z
  later : LowSevenLateData Z U T S L a
  source31_second : W.tail.headD 0=16
  source35_second : P.tail.headD 0=11
  following35_reverse : exitCarry P.tail.tail.reverse 1=0
  following31_reverse : exitCarry W.tail.tail.reverse 0=0
  following33_reverse : exitCarry V.tail.tail.reverse 1=0
  phase32_residual : paddedScan (aligned W.tail.tail 1 0) 1 0
    (3+exitCarry (aligned W.tail.tail 1 0).reverse 0) 8=V.tail.tail++[16]
  phase34_residual : paddedScan (aligned V.tail.tail 0 1) 1 1
    (4+exitCarry (aligned V.tail.tail 0 1).reverse 1) 4=P.tail.tail++[10]
  phase36_residual : paddedScan (aligned P.tail.tail 1 1) 0 0
    (3+exitCarry (aligned P.tail.tail 1 1).reverse 0) 2=Z.tail.tail++[4]
  following31_state : Terminal16State (W.tail.tail++[10]) 8
  following35_state : Terminal16State (P.tail.tail++[10,13]) 5
  following37_bounds : 4≤Z.tail.tail.headD 0 ∧ Z.tail.tail.headD 0≤6
  following37_reverse : exitCarry Z.tail.tail.reverse 0=0

/-- The complete phase32/34 maps force the two zero source ports used by
the low-zero raw theorem. Its SAME phase36 target supplies the exact
input for the low-seven late continuation. -/
theorem low_eleven_zero_complete_coupling
    (W V P Z U T S L : List Nat) (a : Nat)
    (hEarly : FifteenSixteenSourceData W V P Z)
    (hLate : CompleteWordData Z U T S L a)
    (hWHead : W.tail.headD 0=16)
    (hPHead : P.tail.headD 0=11)
    (hCZero : exitCarry P.tail.tail.reverse 1=0) :
    LowElevenZeroCompleteData W V P Z U T S L a := by
  let W0 := W.tail
  let V0 := V.tail
  let P0 := P.tail
  let Z0 := Z.tail
  let A := W.tail.tail
  let B := V.tail.tail
  let C := P.tail.tail
  let D := Z.tail.tail
  have hWWord : W0=16::A := word_of_nonzero_head W.tail 16 (by decide) hWHead
  have hPWord : P0=11::C := word_of_nonzero_head P.tail 11 (by decide) hPHead
  have hA : bounded A := fun n hn =>
    hEarly.earlier.tail31_bounded n (List.mem_of_mem_tail hn)
  have hB : bounded B := fun n hn =>
    hEarly.earlier.tail33_bounded n (List.mem_of_mem_tail hn)
  have hC : bounded C := fun n hn =>
    hEarly.earlier.tail35_bounded n (List.mem_of_mem_tail hn)
  have hD : bounded D := fun n hn =>
    hEarly.earlier.tail37_bounded n (List.mem_of_mem_tail hn)
  let r := exitCarry A.reverse 0
  let s := exitCarry B.reverse 1
  have hr : r≤1 := exit_bound A.reverse 0 (by decide)
    (fun n hn => hA n (List.mem_reverse.mp hn))
  have hs : s≤1 := exit_bound B.reverse 1 (by decide)
    (fun n hn => hB n (List.mem_reverse.mp hn))
  let JA := aligned A 1 0
  have hMod16 : (16+r)%10=6+r := by omega
  have hSum16 : 7+(6+r)=13+r := by omega
  have hImageW : aligned W0 1 0=(13+r)::JA := by
    simpa only [r,JA,hMod16,hSum16,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 1 0) hWWord).trans
        (aligned_cons 16 A 1 0)
  have hJA : bounded JA := fun n hn =>
    hEarly.earlier.image32_tail_bounded n
      (by change n∈aligned W0 1 0; rw [hImageW]; exact List.mem_cons_of_mem (13+r) hn)
  let qA := exitCarry JA.reverse 0
  have hqA : qA≤1 := exit_bound JA.reverse 0 (by decide)
    (fun n hn => hJA n (List.mem_reverse.mp hn))
  have hImageWReverse : exitCarry (aligned W0 1 0).reverse 0=1 := by
    have hh : (13+r+qA)/10=1 := by omega
    simpa only [hImageW,List.reverse_cons,exit_append,exitCarry,qA] using hh
  have hMod13 : (13+r)%10=3+r := by omega
  have hDiv13 : (13+r)/10=1 := by omega
  have hHead32 : (13+r)%10+4=7+r := by omega
  have hCons32 : (7+r)::paddedScan JA 1 0 ((13+r+qA)%10) 8=V0++[16] := by
    have hh := hEarly.earlier.phase32_tail_map
    change paddedScan (aligned W0 1 0) 0 0
      (3+exitCarry (aligned W0 1 0).reverse 0) 8=V0++[16] at hh
    rw [hImageWReverse,hImageW,padded_scan_cons] at hh
    simpa only [Nat.add_zero,Nat.reduceAdd,hHead32,hDiv13,qA] using hh
  have hVNe : V0≠[] := by
    intro hNil
    have hh := hEarly.target33_bounds.1
    change 5≤V0.headD 0 at hh
    simp only [hNil,List.headD_nil] at hh
    omega
  have hVHead : V0.headD 0=7+r := by
    obtain ⟨v,F,hVF⟩ := List.exists_cons_of_ne_nil hVNe
    have hh := congrArg (fun X : List Nat => X.headD 0) hCons32
    simpa only [hVF,List.cons_append,List.headD_cons] using hh.symm
  have hVWord : V0=(7+r)::B :=
    word_of_nonzero_head V0 (7+r) (by omega) hVHead
  let JB := aligned B 0 1
  have hVMod : (7+r)%10=7+r := by omega
  have hVBMod : (7+r+s)%10=7+r+s := by omega
  have hVDiv : (7+r)/10=0 := by omega
  have hVSum : (7+r)+(7+r+s)=14+2*r+s := by omega
  have hImageV : aligned V0 0 1=(14+2*r+s)::JB := by
    simpa only [Nat.add_zero,hVMod,hVBMod,hVDiv,hVSum,s,JB] using
      (congrArg (fun X : List Nat => aligned X 0 1) hVWord).trans
        (aligned_cons (7+r) B 0 1)
  have hJB : bounded JB := fun n hn =>
    hEarly.earlier.image34_tail_bounded n
      (by change n∈aligned V0 0 1; rw [hImageV]; exact List.mem_cons_of_mem (14+2*r+s) hn)
  let qB := exitCarry JB.reverse 1
  have hqB : qB≤1 := exit_bound JB.reverse 1 (by decide)
    (fun n hn => hJB n (List.mem_reverse.mp hn))
  have hImageVReverse : exitCarry (aligned V0 0 1).reverse 1=1 := by
    have hh : (14+2*r+s+qB)/10=1 := by omega
    simpa only [hImageV,List.reverse_cons,exit_append,exitCarry,qB] using hh
  have hVZero : exitCarry V0.reverse 1=0 := hEarly.target33_reverse
  have hHead34 : (14+2*r+s+1)%10+6=11+2*r+s := by omega
  have hPorts : r=0 ∧ s=0 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hEarly.earlier.phase34_tail_map
    change (paddedScan (aligned V0 0 1) 1 1
      (5+exitCarry V0.reverse 1+exitCarry (aligned V0 0 1).reverse 1) 4).headD 0=
        (P0++[10]).headD 0 at hh
    rw [hVZero,hImageVReverse,hImageV,padded_scan_cons,hPWord] at hh
    simp only [Nat.add_zero,Nat.reduceAdd,List.cons_append,List.headD_cons,hHead34] at hh
    constructor <;> omega
  have hRaw32 : paddedScan JA 1 0 (3+qA) 8=B++[16] := by
    have hh := congrArg List.tail hCons32
    rw [hVWord] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    have hMod : (13+r+qA)%10=3+qA := by omega
    simpa only [hMod] using hh
  have hCleanImageV : aligned V0 0 1=14::JB := by
    simpa only [hPorts.1,hPorts.2,Nat.reduceMul,Nat.reduceAdd] using hImageV
  have hRaw34 : paddedScan JB 1 1 (4+qB) 4=C++[10] := by
    have hh := hEarly.earlier.phase34_tail_map
    change paddedScan (aligned V0 0 1) 1 1
      (5+exitCarry V0.reverse 1+exitCarry (aligned V0 0 1).reverse 1) 4=P0++[10] at hh
    rw [hVZero,hImageVReverse,hCleanImageV,padded_scan_cons,hPWord] at hh
    have ht := congrArg List.tail hh
    have hMod : (14+qB)%10=4+qB := by omega
    simpa only [List.cons_append,List.tail_cons,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,qB,hMod] using ht
  have hCZeroLocal : exitCarry C.reverse 1=0 := hCZero
  have hPReverse : exitCarry P0.reverse 1=1 := by
    simp only [hPWord,List.reverse_cons,exit_append,exitCarry,hCZeroLocal,
      Nat.reduceAdd,Nat.reduceDiv]
  let JC := aligned C 1 1
  have hImageP : aligned P0 1 1=3::JC := by
    simpa only [hCZeroLocal,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,JC] using
      (congrArg (fun X : List Nat => aligned X 1 1) hPWord).trans
        (aligned_cons 11 C 1 1)
  have hJC : bounded JC := fun n hn =>
    hEarly.earlier.image36_tail_bounded n
      (by change n∈aligned P0 1 1; rw [hImageP]; exact List.mem_cons_of_mem 3 hn)
  let qC := exitCarry JC.reverse 0
  have hqC : qC≤1 := exit_bound JC.reverse 0 (by decide)
    (fun n hn => hJC n (List.mem_reverse.mp hn))
  have hImagePReverse : exitCarry (aligned P0 1 1).reverse 0=0 := by
    have hh : (3+qC)/10=0 := by omega
    simpa only [hImageP,List.reverse_cons,exit_append,exitCarry,qC] using hh
  have hCons36 : 7::paddedScan JC 0 0 (3+qC) 2=Z0++[4] := by
    have hh := hEarly.earlier.phase36_tail_map
    change paddedScan (aligned P0 1 1) 0 0
      (3+2*exitCarry V0.reverse 1+exitCarry P0.reverse 1+
        exitCarry (aligned P0 1 1).reverse 0) 2=Z0++[4] at hh
    rw [hVZero,hPReverse,hImagePReverse,hImageP,padded_scan_cons] at hh
    have hMod : (3+qC)%10=3+qC := by omega
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,qC,hMod] using hh
  have hZ0Ne : Z0≠[] := by
    intro hNil
    have hh := congrArg (fun X : List Nat => X.headD 0) hCons36
    have hFalse : (7 : Nat)=4 := by
      simpa only [hNil,List.nil_append,List.headD_cons] using hh
    omega
  have hZ0Head : Z0.headD 0=7 := by
    obtain ⟨z,F,hZF⟩ := List.exists_cons_of_ne_nil hZ0Ne
    have hh := congrArg (fun X : List Nat => X.headD 0) hCons36
    simpa only [hZF,List.cons_append,List.headD_cons] using hh.symm
  have hZ0Word : Z0=7::D := word_of_nonzero_head Z0 7 (by decide) hZ0Head
  have hRaw36 : paddedScan JC 0 0 (3+qC) 2=D++[4] := by
    have hh := congrArg List.tail hCons36
    simpa only [hZ0Word,List.cons_append,List.tail_cons] using hh
  have hStateA : Terminal16State (A++[10]) 8 := by
    have hh : Terminal16State (16::(A++[10])) 8 := by
      simpa only [hWWord,List.cons_append] using hEarly.earlier.tail31_state
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (A++[10]) 8 16 hh (by decide) (by decide)
  have hStateC : Terminal16State (C++[10,13]) 5 := by
    have hh : Terminal16State (11::(C++[10,13])) 6 := by
      have hp := hEarly.earlier.tail35_state
      change Terminal16State (P0++[10,13]) (6+exitCarry V0.reverse 1) at hp
      simpa only [hVZero,Nat.add_zero,hPWord,List.cons_append] using hp
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (C++[10,13]) 6 11 hh (by decide) (by decide)
  obtain ⟨v,hv,hvBit,hAWord,hATail,hAImage,hBWord,hBTail,
      hCWord,hCIfZero,hDWord,hDReverse,hDLower,hDUpper⟩ :=
    low_eleven_zero_port_following A B C D hA hB hC hD hJA hJB hJC
      hStateA hStateC hPorts.1 hPorts.2 hCZeroLocal hRaw32 hRaw34 hRaw36
  have hZFirst : Z=10::Z0 := by
    have hh := hEarly.word37
    change Z=(9+exitCarry P0.reverse 1)::Z0 at hh
    simpa only [hPReverse,Nat.reduceAdd] using hh
  have hZFull : Z=10::7::D :=
    hZFirst.trans (congrArg (fun X : List Nat => 10::X) hZ0Word)
  have hLowLate := ten_seven_zero_complete_late Z U T S L a hLate hZFull hDReverse
  exact
    { earlier := hEarly
      later := hLowLate
      source31_second := hWHead
      source35_second := hPHead
      following35_reverse := hCZero
      following31_reverse := hPorts.1
      following33_reverse := hPorts.2
      phase32_residual := hRaw32
      phase34_residual := hRaw34
      phase36_residual := hRaw36
      following31_state := hStateA
      following35_state := hStateC
      following37_bounds := ⟨hDLower,hDUpper⟩
      following37_reverse := hDReverse }

#print axioms low_eleven_zero_complete_coupling
end B581DLowElevenZeroCompleteCoupling
end UniformCapLeftTailDynamics
