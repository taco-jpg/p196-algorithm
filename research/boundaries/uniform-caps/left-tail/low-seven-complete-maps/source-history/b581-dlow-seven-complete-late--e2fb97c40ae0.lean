import P196.UniformCapLeftTailDynamics.RootEightB581DPhaseThirtyEightFortyFourSourcePartition

/-! Exact low-zero continuation through the SAME complete late maps.
The input prefix10,7 and its following reverse0 port are retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DPhaseThirtyEightFortyFourSourcePartition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DLowSevenCompleteLate

private theorem split_unequal_border
    (x b : Nat) (R X : List Nat) (hxb : x≠b)
    (h : x::X=R++[b]) :
    R=x::R.tail ∧ X=R.tail++[b] := by
  cases R with
  | nil =>
    have hh : x=b := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun Y : List Nat => Y.headD 0) h
    exact False.elim (hxb hh)
  | cons y A =>
    have hh : x=y := by
      simpa only [List.cons_append,List.headD_cons] using
        congrArg (fun Y : List Nat => Y.headD 0) h
    have ht : X=A++[b] := by
      simpa only [List.cons_append,List.tail_cons] using congrArg List.tail h
    exact ⟨congrArg (fun k : Nat => k::A) hh.symm,ht⟩

structure LowSevenLateData (Z U T S L : List Nat) (a : Nat) : Prop where
  complete : CompleteWordData Z U T S L a
  word37 : Z=10::7::Z.tail.tail
  following37_reverse : exitCarry Z.tail.tail.reverse 0=0
  reverse37 : exitCarry Z.reverse 0=1
  image38_word : aligned Z 1 0=1::15::aligned Z.tail.tail 0 0
  image38_reverse : exitCarry (aligned Z 1 0).reverse 0=0
  word39 : U=4::7::U.tail.tail
  phase38_residual : phase38Scan (aligned Z.tail.tail 0 0) 1
    (5+exitCarry (aligned Z.tail.tail 0 0).reverse 0)=U.tail.tail
  tail39_reverse : exitCarry U.tail.reverse 1=0
  reverse39 : exitCarry U.reverse 1=0
  coefficient40 : a=3
  image40_reverse : exitCarry (aligned U 1 1).reverse 1=1
  word41 : T=13::T.tail
  tail41_nonempty : T.tail≠[]
  tail41_word : T.tail=(4+exitCarry U.tail.tail.reverse 1)::T.tail.tail
  tail41_reverse : exitCarry T.tail.reverse 1=0
  reverse41 : exitCarry T.reverse 1=1
  phase40_residual : paddedScan (aligned U.tail 0 1) 0 1 0 4=T.tail++[10]
  image42_word : aligned T 0 1=6::aligned T.tail 1 1
  image42_reverse : exitCarry (aligned T 0 1).reverse 0=0
  word43 : S=12::10::S.tail.tail
  phase42_residual : paddedScan (aligned T 0 1) 1 0 3 2=S.tail++[4]
  phase42_second_residual : paddedScan (aligned T.tail 1 1) 0 0
    (6+exitCarry (aligned T.tail 1 1).reverse 0) 2=S.tail.tail++[4]
  state43 : Terminal16State (S++[4,10]) 8
  following43_state : Terminal16State (S.tail.tail++[4,10]) 6
  following43_nonempty : S.tail.tail≠[]

/-- The low-zero phase37 prefix gives exact phase39 prefix[4,7],
phase41 head13, and phase43 prefix[12,10]. Every map is attached to
the SAME CompleteWordData; no source11 or new trajectory premise occurs. -/
theorem ten_seven_zero_complete_late
    (Z U T S L : List Nat) (a : Nat)
    (hData : CompleteWordData Z U T S L a)
    (hZWord : Z=10::7::Z.tail.tail)
    (hDZero : exitCarry Z.tail.tail.reverse 0=0) :
    LowSevenLateData Z U T S L a := by
  let D := Z.tail.tail
  let J := aligned D 0 0
  have hZLocal : Z=10::7::D := hZWord
  have hDLocal : exitCarry D.reverse 0=0 := hDZero
  have hZReverse : exitCarry Z.reverse 0=1 := by
    simp only [hZLocal,List.reverse_cons,exit_append,exitCarry,hDLocal,
      Nat.reduceAdd,Nat.reduceDiv]
  have hZTailReverse : exitCarry (7::D).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hDLocal,
      Nat.reduceAdd,Nat.reduceDiv]
  have hImageTail : aligned (7::D) 1 0=15::J := by
    simpa only [hDLocal,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J] using
      aligned_cons 7 D 1 0
  have hImageZ : aligned Z 1 0=1::15::J := by
    have hh := (congrArg (fun X : List Nat => aligned X 1 0) hZLocal).trans
      (aligned_cons 10 (7::D) 1 0)
    simpa only [hZTailReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hImageTail] using hh
  have hJ : bounded J := fun n hn => hData.image38_bounded n
    (by rw [hImageZ]; exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem 15 hn))
  let u := exitCarry J.reverse 0
  have hu : u≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hMiddleReverse : exitCarry (15::J).reverse 0=1 := by
    have hh : (15+u)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,u] using hh
  have hImageZReverse : exitCarry (aligned Z 1 0).reverse 0=0 := by
    have hh : (1+(15+u)/10)/10=0 := by omega
    simpa only [hImageZ,List.reverse_cons,exit_append,exitCarry,u] using hh
  have hMod15 : (15+u)%10=5+u := by omega
  have hUExact : 4::7::phase38Scan J 1 (5+u)=U := by
    have hh := hData.map38
    rw [hZReverse,hImageZReverse,hImageZ,phase38_scan_cons] at hh
    simp only [hMiddleReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hh
    rw [phase38_scan_cons] at hh
    simpa only [u,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hMod15] using hh
  have hUWord : U=4::7::U.tail.tail := by
    have ht := congrArg (fun X : List Nat => X.tail.tail) hUExact
    simp only [List.tail_cons] at ht
    exact hUExact.symm.trans (congrArg (fun X : List Nat => 4::7::X) ht)
  have hResidual38 : phase38Scan J 1 (5+u)=U.tail.tail := by
    simpa only [List.tail_cons] using
      congrArg (fun X : List Nat => X.tail.tail) hUExact
  let F := U.tail.tail
  let U0 := U.tail
  have hULocal : U=4::7::F := hUWord
  have hUTail : U0=7::F := by
    simpa only [List.tail_cons,U0] using congrArg List.tail hULocal
  have hF : bounded F := fun n hn =>
    hData.bounded39 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  let f := exitCarry F.reverse 1
  have hf : f≤1 := exit_bound F.reverse 1 (by decide)
    (fun n hn => hF n (List.mem_reverse.mp hn))
  have hUTailReverse : exitCarry U0.reverse 1=0 := by
    have hh : (7+f)/10=0 := by omega
    simpa only [hUTail,List.reverse_cons,exit_append,exitCarry,f] using hh
  have hUFirst : U=4::U0 :=
    hULocal.trans (congrArg (fun X : List Nat => 4::X) hUTail.symm)
  have hUReverse : exitCarry U.reverse 1=0 := by
    simp only [hUFirst,List.reverse_cons,exit_append,exitCarry,hUTailReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hA : a=3 := by
    simpa only [hZReverse,hUReverse,Nat.reduceMul,Nat.reduceAdd] using hData.coefficient40
  let H := aligned F 0 1
  have hImageUFirst : aligned U 1 1=9::aligned U0 0 1 := by
    simpa only [hUTailReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 1 1) hUFirst).trans
        (aligned_cons 4 U0 1 1)
  have hMod7 : (7+f)%10=7+f := by omega
  have hSum7 : 7+(7+f)=14+f := by omega
  have hImageUTail : aligned U0 0 1=(14+f)::H := by
    have hh := (congrArg (fun X : List Nat => aligned X 0 1) hUTail).trans
      (aligned_cons 7 F 0 1)
    simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,hMod7,hSum7,H,f] using hh
  have hImageUTailBound : bounded (aligned U0 0 1) := fun n hn =>
    hData.image40_bounded n
      (by rw [hImageUFirst]; exact List.mem_cons_of_mem 9 hn)
  have hH : bounded H := fun n hn => hImageUTailBound n
    (by rw [hImageUTail]; exact List.mem_cons_of_mem (14+f) hn)
  let q := exitCarry H.reverse 1
  have hq : q≤1 := exit_bound H.reverse 1 (by decide)
    (fun n hn => hH n (List.mem_reverse.mp hn))
  have hImageUTailReverse : exitCarry (aligned U0 0 1).reverse 1=1 := by
    have hh : (14+f+q)/10=1 := by omega
    simpa only [hImageUTail,List.reverse_cons,exit_append,exitCarry,q] using hh
  have hImageUReverse : exitCarry (aligned U 1 1).reverse 1=1 := by
    simp only [hImageUFirst,List.reverse_cons,exit_append,exitCarry,
      hImageUTailReverse,Nat.reduceAdd,Nat.reduceDiv]
  have hCons40 : 13::paddedScan (aligned U0 0 1) 0 1 0 4=T++[10] := by
    have hh := hData.map40
    rw [hA,hImageUReverse,hImageUFirst,padded_scan_cons] at hh
    simpa only [hImageUTailReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  obtain ⟨hTWord,hResidual40⟩ :=
    split_unequal_border 13 10 T (paddedScan (aligned U0 0 1) 0 1 0 4)
      (by decide) hCons40
  let T0 := T.tail
  let T1 := T.tail.tail
  have hTLocal : T=13::T0 := hTWord
  have hMod14 : (14+f)%10=4+f := by omega
  have hDiv14 : (14+f)/10=1 := by omega
  have hCons40Tail : (4+f)::paddedScan H 1 1 ((14+f+q)%10) 4=T.tail++[10] := by
    have hh := hResidual40
    rw [hImageUTail,padded_scan_cons] at hh
    simpa only [Nat.add_zero,hMod14,hDiv14,q] using hh
  obtain ⟨hTTailWord,hResidual40Tail⟩ :=
    split_unequal_border (4+f) 10 T.tail
      (paddedScan H 1 1 ((14+f+q)%10) 4) (by omega) hCons40Tail
  have hT0Local : T0=(4+f)::T1 := hTTailWord
  have hTTailNe : T.tail≠[] := by
    intro hNil
    have hh := congrArg List.length hTTailWord
    simp only [hNil,List.length_nil,List.length_cons] at hh
    omega
  have hTFollowing : bounded T.tail.tail := fun n hn =>
    hData.bounded41 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  let v := exitCarry T1.reverse 1
  have hv : v≤1 := exit_bound T1.reverse 1 (by decide)
    (fun n hn => hTFollowing n (List.mem_reverse.mp hn))
  have hTTailReverse : exitCarry T0.reverse 1=0 := by
    have hh : (4+f+v)/10=0 := by omega
    simpa only [hT0Local,List.reverse_cons,exit_append,exitCarry,v] using hh
  have hTReverse : exitCarry T.reverse 1=1 := by
    simp only [hTLocal,List.reverse_cons,exit_append,exitCarry,hTTailReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  let K := aligned T0 1 1
  have hImageT : aligned T 0 1=6::K := by
    simpa only [hTTailReverse,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,K] using
      (congrArg (fun X : List Nat => aligned X 0 1) hTLocal).trans
        (aligned_cons 13 T0 0 1)
  have hK : bounded K := fun n hn =>
    hData.image42_bounded n (by rw [hImageT]; exact List.mem_cons_of_mem 6 hn)
  let r := exitCarry K.reverse 0
  have hr : r≤1 := exit_bound K.reverse 0 (by decide)
    (fun n hn => hK n (List.mem_reverse.mp hn))
  have hImageTReverse : exitCarry (aligned T 0 1).reverse 0=0 := by
    have hh : (6+r)/10=0 := by omega
    simpa only [hImageT,List.reverse_cons,exit_append,exitCarry,r] using hh
  have hPrefixReverse : exitCarry (13::aligned T 0 1).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hImageTReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hMap42 : paddedScan (13::aligned T 0 1) 0 0 9 2=S++[4] := by
    have hh := hData.map42
    rw [hA,hTReverse] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMul,hPrefixReverse] using hh
  have hCons42 : 12::paddedScan (aligned T 0 1) 1 0 3 2=S++[4] := by
    have hh := hMap42
    rw [padded_scan_cons] at hh
    simpa only [hImageTReverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  obtain ⟨hSWord,hResidual42⟩ :=
    split_unequal_border 12 4 S (paddedScan (aligned T 0 1) 1 0 3 2)
      (by decide) hCons42
  have hMod6 : (6+r)%10=6+r := by omega
  have hCons42Tail : 10::paddedScan K 0 0 (6+r) 2=S.tail++[4] := by
    have hh := hResidual42
    rw [hImageT,padded_scan_cons] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hMod6,r] using hh
  obtain ⟨hSTailWord,hResidual42Tail⟩ :=
    split_unequal_border 10 4 S.tail (paddedScan K 0 0 (6+r) 2)
      (by decide) hCons42Tail
  have hSFull : S=12::10::S.tail.tail :=
    hSWord.trans (congrArg (fun X : List Nat => 12::X) hSTailWord)
  let S0 := S.tail
  let S1 := S.tail.tail
  have hSLocal : S=12::S0 := hSWord
  have hS0Local : S0=10::S1 := hSTailWord
  have hPrefixBound : bounded (13::aligned T 0 1) := by
    intro n hn
    rcases List.mem_cons.mp hn with hn|hn
    · omega
    · exact hData.image42_bounded n hn
  have hStateS : Terminal16State (S++[4,10]) 8 := by
    have hh := padded_terminal16_state (13::aligned T 0 1) (S++[4])
      0 0 9 2 8 hPrefixBound (by decide) (by decide) (by decide)
      (by simpa only [hPrefixReverse,Nat.reduceAdd]) hMap42.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hStateFollowing : Terminal16State (S1++[4,10]) 6 := by
    have hFirst : Terminal16State (12::(S0++[4,10])) 8 := by
      simpa only [hSLocal,List.cons_append] using hStateS
    have hStateTail : Terminal16State (S0++[4,10]) 4 := by
      simpa only [Nat.reduceSub] using
        terminal16_normal_step (S0++[4,10]) 8 12 hFirst (by decide) (by decide)
    have hSecond : Terminal16State (10::(S1++[4,10])) 4 := by
      simpa only [hS0Local,List.cons_append] using hStateTail
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (S1++[4,10]) 4 10 hSecond (by decide) (by decide)
  have hSFollowingNe : S1≠[] := by
    intro hNil
    have hh := (terminal16_head_bounds (S1++[4,10]) 6 hStateFollowing).1
    simp only [hNil,List.nil_append,List.cons_append,List.headD_cons,Nat.reduceAdd] at hh
    omega
  exact
    { complete := hData
      word37 := hZWord
      following37_reverse := hDZero
      reverse37 := hZReverse
      image38_word := hImageZ
      image38_reverse := hImageZReverse
      word39 := hUWord
      phase38_residual := hResidual38
      tail39_reverse := hUTailReverse
      reverse39 := hUReverse
      coefficient40 := hA
      image40_reverse := hImageUReverse
      word41 := hTWord
      tail41_nonempty := hTTailNe
      tail41_word := hTTailWord
      tail41_reverse := hTTailReverse
      reverse41 := hTReverse
      phase40_residual := hResidual40
      image42_word := hImageT
      image42_reverse := hImageTReverse
      word43 := hSFull
      phase42_residual := hResidual42
      phase42_second_residual := hResidual42Tail
      state43 := hStateS
      following43_state := hStateFollowing
      following43_nonempty := hSFollowingNe }

#print axioms ten_seven_zero_complete_late
end B581DLowSevenCompleteLate
end UniformCapLeftTailDynamics
