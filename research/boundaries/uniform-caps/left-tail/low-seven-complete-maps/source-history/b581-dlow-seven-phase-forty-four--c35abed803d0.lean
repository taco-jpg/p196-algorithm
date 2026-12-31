import P196.UniformCapLeftTailDynamics.RootEightB581DLowSevenCompleteLate

/-! Exact phase44 continuation of the SAME low-seven complete late record.
The actual source carry and aligned-image carry remain independent.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DLowSevenCompleteLate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DLowSevenPhaseFortyFour

private theorem split_unequal_terminal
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

structure LowSevenFortyFourData (Z U T S L : List Nat) (a : Nat) : Prop where
  earlier : LowSevenLateData Z U T S L a
  source_port_bit : exitCarry S.tail.tail.reverse 0≤1
  image_port_bit : exitCarry (aligned S.tail.tail 1 0).reverse 0≤1
  tail43_reverse : exitCarry S.tail.reverse 0=1
  image44_word : aligned S 1 0=
    6::(1+exitCarry S.tail.tail.reverse 0)::aligned S.tail.tail 1 0
  image44_reverse : exitCarry (aligned S 1 0).reverse 0=0
  word45 : L=9::(7+exitCarry S.tail.tail.reverse 0)::L.tail.tail
  tail45_reverse : exitCarry L.tail.reverse 1=0
  reverse45 : exitCarry L.reverse 1=0
  phase44_residual : paddedScan (aligned S.tail 1 0) 0 0 6 8=L.tail++[16]
  phase44_second_residual : paddedScan (aligned S.tail.tail 1 0) 0 0
    (1+exitCarry S.tail.tail.reverse 0+
      exitCarry (aligned S.tail.tail 1 0).reverse 0) 8=L.tail.tail++[16]
  state45 : Terminal16State (L++[16,16]) 3
  tail45_state : Terminal16State (L.tail++[16,16]) 6
  following45_state : Terminal16State (L.tail.tail++[16,16])
    (1+exitCarry S.tail.tail.reverse 0)
  following45_nonempty : L.tail.tail≠[]
  following45_bounds : exitCarry S.tail.tail.reverse 0≤L.tail.tail.headD 0 ∧
    L.tail.tail.headD 0≤11+exitCarry S.tail.tail.reverse 0

/-- The low-seven arm reaches phase45 prefix[9,7+e] with the SAME
source bit e, actual aligned-image bit q, full phase44 residual and
literal state(1+e). This supplies the exact input to later original maps. -/
theorem low_seven_complete_phase44
    (Z U T S L : List Nat) (a : Nat)
    (hData : LowSevenLateData Z U T S L a) :
    LowSevenFortyFourData Z U T S L a := by
  let R := S.tail.tail
  let S0 := S.tail
  let J := aligned R 1 0
  let e := exitCarry R.reverse 0
  have hR : bounded R := fun n hn =>
    hData.complete.bounded43 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have he : e≤1 := exit_bound R.reverse 0 (by decide)
    (fun n hn => hR n (List.mem_reverse.mp hn))
  have hS0Word : S0=10::R := by
    simpa only [List.tail_cons] using congrArg List.tail hData.word43
  have hSWord : S=12::S0 :=
    hData.word43.trans (congrArg (fun X : List Nat => 12::X) hS0Word.symm)
  have hS0Reverse : exitCarry S0.reverse 0=1 := by
    have hh : (10+e)/10=1 := by omega
    simpa only [hS0Word,List.reverse_cons,exit_append,exitCarry,e] using hh
  have hRem10 : (10+e)%10=e := by omega
  have hImageS0 : aligned S0 1 0=(1+e)::J := by
    have hh := (congrArg (fun X : List Nat => aligned X 1 0) hS0Word).trans
      (aligned_cons 10 R 1 0)
    change aligned S0 1 0=((10+1)%10+(10+e)%10)::J at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,hRem10] using hh
  have hImageS : aligned S 1 0=6::aligned S0 1 0 := by
    simpa only [hS0Reverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 1 0) hSWord).trans
        (aligned_cons 12 S0 1 0)
  have hImageS0Bound : bounded (aligned S0 1 0) := fun n hn =>
    hData.complete.image44_bounded n
      (by rw [hImageS]; exact List.mem_cons_of_mem 6 hn)
  have hJ : bounded J := fun n hn =>
    hImageS0Bound n
      (by rw [hImageS0]; exact List.mem_cons_of_mem (1+e) hn)
  let q := exitCarry J.reverse 0
  have hq : q≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hImageS0Reverse : exitCarry (aligned S0 1 0).reverse 0=0 := by
    have hh : (1+e+q)/10=0 := by omega
    simpa only [hImageS0,List.reverse_cons,exit_append,exitCarry,q] using hh
  have hImageSReverse : exitCarry (aligned S 1 0).reverse 0=0 := by
    simp only [hImageS,List.reverse_cons,exit_append,exitCarry,
      hImageS0Reverse,Nat.reduceAdd,Nat.reduceDiv]
  have hImageSFull : aligned S 1 0=6::(1+e)::J :=
    hImageS.trans (congrArg (fun X : List Nat => 6::X) hImageS0)
  have hCons44 : 9::paddedScan (aligned S0 1 0) 0 0 6 8=L++[16] := by
    have hh := hData.complete.map44
    rw [hImageSReverse,hImageS,padded_scan_cons] at hh
    simpa only [hImageS0Reverse,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  obtain ⟨hLShape,hMap44⟩ :=
    split_unequal_terminal 9 16 L
      (paddedScan (aligned S0 1 0) 0 0 6 8) (by decide) hCons44
  let L0 := L.tail
  let Y := L.tail.tail
  have hLWord : L=9::L0 := hLShape
  have hMod1 : (1+e)%10=1+e := by omega
  have hDiv1 : (1+e)/10=0 := by omega
  have hModTail : (1+e+q)%10=1+e+q := by omega
  have hHead : (1+e)+6=7+e := by omega
  have hCons44Tail : (7+e)::paddedScan J 0 0 (1+e+q) 8=L0++[16] := by
    have hh := hMap44
    rw [hImageS0,padded_scan_cons] at hh
    change ((1+e)%10+6)::paddedScan J ((1+e)/10) 0 ((1+e+q)%10) 8=
      L0++[16] at hh
    simpa only [hMod1,hDiv1,hModTail,hHead] using hh
  obtain ⟨hL0Shape,hMapY⟩ :=
    split_unequal_terminal (7+e) 16 L0
      (paddedScan J 0 0 (1+e+q) 8) (by omega) hCons44Tail
  have hL0Word : L0=(7+e)::Y := hL0Shape
  have hLFull : L=9::(7+e)::Y :=
    hLWord.trans (congrArg (fun X : List Nat => 9::X) hL0Word)
  have hY : bounded Y := fun n hn =>
    hData.complete.bounded45 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have hYBit : exitCarry Y.reverse 1≤1 := exit_bound Y.reverse 1 (by decide)
    (fun n hn => hY n (List.mem_reverse.mp hn))
  have hL0Reverse : exitCarry L0.reverse 1=0 := by
    have hh : (7+e+exitCarry Y.reverse 1)/10=0 := by omega
    simpa only [hL0Word,List.reverse_cons,exit_append,exitCarry] using hh
  have hLReverse : exitCarry L.reverse 1=0 := by
    simp only [hLWord,List.reverse_cons,exit_append,exitCarry,
      hL0Reverse,Nat.reduceAdd,Nat.reduceDiv]
  have hStateL : Terminal16State (L++[16,16]) 3 := by
    have hh := padded_terminal16_state (aligned S 1 0) (L++[16]) 0 0
      (3+exitCarry (aligned S 1 0).reverse 0) 8 3
      hData.complete.image44_bounded (by decide) (by decide) (by decide)
      (by simp only [Nat.add_zero]) hData.complete.map44.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hStateL0 : Terminal16State (L0++[16,16]) 6 := by
    have hh : Terminal16State (9::(L0++[16,16])) 3 := by
      simpa only [hLWord,List.cons_append] using hStateL
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (L0++[16,16]) 3 9 hh (by decide) (by decide)
  have hStateY : Terminal16State (Y++[16,16]) (1+e) := by
    have hh : Terminal16State ((7+e)::(Y++[16,16])) 6 := by
      simpa only [hL0Word,List.cons_append] using hStateL0
    have hDiff : 7+e-6=1+e := by omega
    simpa only [hDiff] using
      terminal16_normal_step (Y++[16,16]) 6 (7+e) hh (by omega) (by omega)
  have hYNe : Y≠[] := by
    intro hNil
    have hh := (terminal16_head_bounds (Y++[16,16]) (1+e) hStateY).2
    simp only [hNil,List.nil_append,List.cons_append,List.headD_cons] at hh
    omega
  have hYBounds : e≤Y.headD 0 ∧ Y.headD 0≤11+e := by
    obtain ⟨hLo,hHi⟩ := terminal16_head_bounds (Y++[16,16]) (1+e) hStateY
    cases hYEq : Y with
    | nil => exact False.elim (hYNe hYEq)
    | cons y B =>
      simp only [hYEq,List.cons_append,List.headD_cons] at hLo hHi ⊢
      constructor <;> omega
  exact
    { earlier := hData
      source_port_bit := he
      image_port_bit := hq
      tail43_reverse := hS0Reverse
      image44_word := hImageSFull
      image44_reverse := hImageSReverse
      word45 := hLFull
      tail45_reverse := hL0Reverse
      reverse45 := hLReverse
      phase44_residual := hMap44
      phase44_second_residual := hMapY
      state45 := hStateL
      tail45_state := hStateL0
      following45_state := hStateY
      following45_nonempty := hYNe
      following45_bounds := hYBounds }

#print axioms low_seven_complete_phase44
end B581DLowSevenPhaseFortyFour
end UniformCapLeftTailDynamics
