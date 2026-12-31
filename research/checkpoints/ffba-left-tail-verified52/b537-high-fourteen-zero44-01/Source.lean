import P196.UniformCapLeftTailDynamics.RootEightB581DHighFourteenCompleteCoupling

/-! The zero high14 phase43 following port has a positive SAME phase45 tail
port. The complete map, actual aligned-image carry and literal terminal
borders remain. Together with the parent inequality, the two ports sum to1.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DHighFourteenCompleteCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHighFourteenPhaseFortyFourZero

private theorem split_fourteen_fifteen_border
    (X F : List Nat) (q : Nat) (hq : q≤1)
    (h : (14+q)::F=X++[16]) :
    X=(14+q)::X.tail ∧ F=X.tail++[16] := by
  cases X with
  | nil =>
    have hh : 14+q=16 := by
      simpa only [List.nil_append,List.headD_cons] using
        congrArg (fun Y : List Nat => Y.headD 0) h
    omega
  | cons x A =>
    have hh : 14+q=x := by
      simpa only [List.cons_append,List.headD_cons] using
        congrArg (fun Y : List Nat => Y.headD 0) h
    have ht : F=A++[16] := by
      simpa only [List.cons_append,List.tail_cons] using congrArg List.tail h
    exact ⟨congrArg (fun k : Nat => k::A) hh.symm,ht⟩

/-- The complete zero-port phase44 branch. The witness q is the actual
aligned-image reverse0 carry. Its zero case has a literal state9 tail;
its one case forces that same tail's reverse1 to0 by terminal excess. -/
theorem phase43_following_zero_phase45_positive
    (W V P Z U T S L : List Nat) (a : Nat)
    (hData : HighFourteenCompleteData W V P Z U T S L a)
    (hZero : exitCarry S.tail.tail.reverse 0=0) :
    HighFourteenCompleteData W V P Z U T S L a ∧
    ∃ q, q=exitCarry (aligned S.tail.tail 1 0).reverse 0 ∧ q≤1 ∧
      L=8::(14+q)::L.tail.tail ∧ exitCarry L.tail.reverse 1=1 ∧
      Terminal16State (L.tail++[16,16]) 5 ∧
      paddedScan (aligned S.tail.tail 1 0) 0 0 ((9+q)%10) 8=
        L.tail.tail++[16] ∧
      (q=0 → Terminal16State (L.tail.tail++[16,16]) 9) ∧
      (q=1 → exitCarry L.tail.tail.reverse 1=0 ∧ L.tail.tail≠[]) := by
  let R := S.tail.tail
  let S0 := S.tail
  let Y := L.tail.tail
  let L0 := L.tail
  let J := aligned R 1 0
  have hRZero : exitCarry R.reverse 0=0 := hZero
  have hS0Word : S0=9::R := by
    simpa only [List.tail_cons] using congrArg List.tail hData.word43
  have hSWord : S=12::S0 :=
    hData.word43.trans (congrArg (fun X : List Nat => 12::X) hS0Word.symm)
  have hS0Reverse : exitCarry S0.reverse 0=0 := by
    simp only [hS0Word,List.reverse_cons,exit_append,exitCarry,hRZero,
      Nat.reduceAdd,Nat.reduceDiv]
  have hImageS0 : aligned S0 1 0=9::J := by
    simpa only [hRZero,Nat.add_zero,Nat.zero_add,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,J] using
      (congrArg (fun X : List Nat => aligned X 1 0) hS0Word).trans
        (aligned_cons 9 R 1 0)
  have hImageS : aligned S 1 0=5::aligned S0 1 0 := by
    simpa only [hS0Reverse,Nat.add_zero,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv] using
      (congrArg (fun X : List Nat => aligned X 1 0) hSWord).trans
        (aligned_cons 12 S0 1 0)
  have hImageS0Bound : bounded (aligned S0 1 0) := fun n hn =>
    hData.later.image44_bounded n
      (by rw [hImageS]; exact List.mem_cons_of_mem 5 hn)
  have hJ : bounded J := fun n hn =>
    hImageS0Bound n (by rw [hImageS0]; exact List.mem_cons_of_mem 9 hn)
  let q := exitCarry J.reverse 0
  have hq : q≤1 := exit_bound J.reverse 0 (by decide)
    (fun n hn => hJ n (List.mem_reverse.mp hn))
  have hQuot : (9+q)/10=q := by omega
  have hImageS0Reverse : exitCarry (aligned S0 1 0).reverse 0=q := by
    simpa only [hImageS0,List.reverse_cons,exit_append,exitCarry,q]
      using hQuot
  have hCons44 : (14+q)::paddedScan J 0 0 ((9+q)%10) 8=L0++[16] := by
    have hh := hData.phase44_residual
    change paddedScan (aligned S0 1 0) 0 0
      (5+exitCarry S0.reverse 0+exitCarry (aligned S0 1 0).reverse 0) 8=
        L0++[16] at hh
    rw [hS0Reverse,hImageS0Reverse,hImageS0,padded_scan_cons] at hh
    change (9+(5+q))::paddedScan J 0 0 ((9+q)%10) 8=L0++[16] at hh
    have hHead : 9+(5+q)=14+q := by omega
    simpa only [hHead] using hh
  obtain ⟨hL0Shape,hMapY⟩ :=
    split_fourteen_fifteen_border L0
      (paddedScan J 0 0 ((9+q)%10) 8) q hq hCons44
  have hL0Word : L0=(14+q)::Y := hL0Shape
  have hLWord : L=8::L0 := by
    have hh := hData.word45
    change L=(8+exitCarry S0.reverse 0)::L0 at hh
    simpa only [hS0Reverse,Nat.add_zero] using hh
  have hLFull : L=8::(14+q)::Y :=
    hLWord.trans (congrArg (fun X : List Nat => 8::X) hL0Word)
  have hY : bounded Y := fun n hn =>
    hData.later.bounded45 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have hYBit : exitCarry Y.reverse 1≤1 := exit_bound Y.reverse 1 (by decide)
    (fun n hn => hY n (List.mem_reverse.mp hn))
  have hL0Reverse : exitCarry L0.reverse 1=1 := by
    have hh : (14+q+exitCarry Y.reverse 1)/10=1 := by omega
    simpa only [hL0Word,List.reverse_cons,exit_append,exitCarry] using hh
  have hStateL : Terminal16State (L++[16,16]) 3 := by
    have hh := padded_terminal16_state (aligned S 1 0) (L++[16]) 0 0
      (3+exitCarry (aligned S 1 0).reverse 0) 8 3
      hData.later.image44_bounded (by decide) (by decide) (by decide)
      (by simp only [Nat.add_zero]) hData.later.map44.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hStateL0 : Terminal16State (L0++[16,16]) 5 := by
    have hh : Terminal16State (8::(L0++[16,16])) 3 := by
      simpa only [hLWord,List.cons_append] using hStateL
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (L0++[16,16]) 3 8 hh (by decide) (by decide)
  have hIfZero : q=0 → Terminal16State (Y++[16,16]) 9 := by
    intro hqZero
    have hh : Terminal16State (14::(Y++[16,16])) 5 := by
      simpa only [hL0Word,hqZero,Nat.add_zero,List.cons_append] using hStateL0
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (Y++[16,16]) 5 14 hh (by decide) (by decide)
  have hIfOne : q=1 → exitCarry Y.reverse 1=0 ∧ Y≠[] := by
    intro hqOne
    have hState : Terminal16State ((5+10)::(Y++[16,16])) 5 := by
      simpa only [hL0Word,hqOne,Nat.reduceAdd,List.cons_append] using hStateL0
    have hPad : bounded (Y++[16,16]) := by
      intro n hn
      rcases List.mem_append.mp hn with hn|hn
      · exact hY n hn
      · rcases List.mem_cons.mp hn with hn|hn
        · subst n
          decide
        · have hh : n=16 := List.mem_singleton.mp hn
          subst n
          decide
    have hYZero : exitCarry Y.reverse 1=0 := by
      by_cases hZeroY : exitCarry Y.reverse 1=0
      · exact hZeroY
      · have hOneY : exitCarry Y.reverse 1=1 := by omega
        have hPadR : exitCarry (Y++[16,16]).reverse 1=1 := by
          simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
            List.nil_append,List.cons_append,exit_append,exitCarry,
            Nat.reduceAdd,Nat.reduceDiv] using hOneY
        exact False.elim (terminal16_excess_reverse_impossible
          (Y++[16,16]) 5 hState hPad hPadR)
    have hYNe : Y≠[] := by
      intro hNil
      have hh : (1 : Nat)=0 := by
        simpa only [hNil,List.reverse_nil,exitCarry] using hYZero
      omega
    exact ⟨hYZero,hYNe⟩
  exact ⟨hData,q,rfl,hq,hLFull,hL0Reverse,hStateL0,hMapY,hIfZero,hIfOne⟩

/-- The high14 phase43 following port and the SAME phase45 tail port are
complementary. The parent already excludes their double-positive case;
the complete phase44 zero branch excludes their double-zero case. -/
theorem phase44_reverse_ports_complementary
    (W V P Z U T S L : List Nat) (a : Nat)
    (hData : HighFourteenCompleteData W V P Z U T S L a) :
    HighFourteenCompleteData W V P Z U T S L a ∧
      exitCarry S.tail.tail.reverse 0+exitCarry L.tail.reverse 1=1 := by
  have hR : bounded S.tail.tail := fun n hn =>
    hData.later.bounded43 n (List.mem_of_mem_tail (List.mem_of_mem_tail hn))
  have hRBit : exitCarry S.tail.tail.reverse 0≤1 :=
    exit_bound S.tail.tail.reverse 0 (by decide)
      (fun n hn => hR n (List.mem_reverse.mp hn))
  refine ⟨hData,?_⟩
  by_cases hZero : exitCarry S.tail.tail.reverse 0=0
  · obtain ⟨_,q,_,_,_,hPort,_,_,_,_⟩ :=
      phase43_following_zero_phase45_positive W V P Z U T S L a hData hZero
    omega
  · have hOne : exitCarry S.tail.tail.reverse 0=1 := by omega
    have hPair := hData.phase44_carry_pair
    omega

end B581DHighFourteenPhaseFortyFourZero
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHighFourteenPhaseFortyFourZero.phase43_following_zero_phase45_positive
#print axioms UniformCapLeftTailDynamics.B581DHighFourteenPhaseFortyFourZero.phase44_reverse_ports_complementary
