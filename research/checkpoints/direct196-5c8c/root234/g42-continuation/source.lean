import Lean
import P196.Direct196Overflow.COneAOneG42G47EighthLower

/-!
SOURCE_ONLY_UNCOMPILED.
The caller supplies the SAME actual G,H,J rows and full maps.
The G42 paired alternatives force an exact shared cut and next triple.
No new predecessor factory, inverse certificate, pruning, or orbit data.
-/
namespace Direct196Overflow.COneAOneG42PairedHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG42History[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.COneAOneG42G47EighthLower
  let space := `Direct196Overflow.COneAOneG42G47EighthLower
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseG42HistoryOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseG42HistoryLift[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.EighthBoundaryLift
  let space := `Direct196Overflow.EighthBoundaryLift
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem flat_sixteen (a b : Nat) (bit : b≤1)
    (reverse : (a+b)/10=0)
    (emitted : 16=(a+1)%10+(a+b)%10) : a=7 ∧ b=1 := by
  have upper : a≤9 := by omega
  by_cases last : a=9
  · subst a
    have zero : b=0 := by omega
    omega
  · have before : a+1<10 := by omega
    omega

private theorem flat_next_pair (a b z : Nat)
    (bound : a≤18) (bit : b≤1)
    (reverse : (a+b)/10=1)
    (emitted : z=a%10+(a+b)%10)
    (pair : z=2 ∨ z=11) :
    (a=11 ∧ b=0 ∧ z=2) ∨ (a=15 ∧ b=1 ∧ z=11) := by
  have low : 9≤a := by omega
  by_cases edge : a=9
  · subst a
    rcases pair with two | eleven <;> omega
  · have ordinary : 10≤a := by omega
    rcases pair with two | eleven <;> omega

theorem actual_g42_paired_history
    (t n H J : Nat) (d h j : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,7,16,2])
    (nextH : nextWidth (columnSum h H) H=n)
    (nextJ : nextWidth (columnSum j J) J=H)
    (mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)
    (mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)
    (g7 : columnSum d n 7=16)
    (g8 : columnSum d n 8=2 ∨ columnSum d n 8=11) :
    13≤n ∧ 19≤t ∧
    wordPrefix (columnSum h H) 7=[5,7,10,17,13,7,11] ∧
    carry (columnSum h H) H=0 ∧ H=n ∧
    carry (columnSum j J) J=1 ∧ J+1=H ∧
    columnSum j J 0=14 ∧ columnSum j J 6=17 ∧
    columnSum j J 7=9 ∧ columnSum h H 7=7 ∧
    carry (columnSum h H) 7=1 ∧ carry (columnSum h H) (H-7)=0 ∧
    carry (columnSum h H) 8=0 ∧ carry (columnSum h H) (H-8)=1 ∧
    carry (columnSum j J) 7=1 ∧ carry (columnSum j J) (J-7)=0 ∧
    carry (columnSum j J) 8=1 ∧ carry (columnSum j J) (J-8)=0 ∧
    ((columnSum j J 8=1 ∧ columnSum h H 8=11 ∧
      columnSum d n 8=2 ∧ carry (columnSum h H) (H-9)=0) ∨
     (columnSum j J 8=5 ∧ columnSum h H 8=15 ∧
      columnSum d n 8=11 ∧ carry (columnSum h H) (H-9)=1)) ∧
    carry (columnSum j J) 9=0 ∧ carry (columnSum h H) 9=1 := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique canG canU
  have three : 3≤n := by omega
  have adG := canonical_admissible _ _ _ canG
  have adH := canonical_admissible _ _ _ canH
  have adJ := canonical_admissible _ _ _ canJ
  have room : 13≤n :=
    reuseG42History[room_of_head] false n (columnSum d n) three adG headG
  have clock : 19≤t := by omega
  have upperH : n≤H+1 := by
    rw [←nextH]
    unfold nextWidth
    split <;> omega
  have rawH := actual_mem_prefixPredecessors (columnSum h H) H 7
    adH (by decide) (by omega)
  have projectedH :=
    reuseG42HistoryOriginal[prefix_congr] (nextColumns (columnSum h H) H)
      (columnSum d n) n 7 (by omega) mapH
  rw [projectedH,headG] at rawH
  have headH := reuseG42History[raw_parent] false
    (wordPrefix (columnSum h H) 7) (fastPrefixPredecessors_mem_iff.mpr rawH)
  change wordPrefix (columnSum h H) 7=[5,7,10,17,13,7,11] at headH
  have h0 : columnSum h H 0=5 :=
    congrArg (fun w : List Nat => w.getD 0 0) headH
  have h1 : columnSum h H 1=7 :=
    congrArg (fun w : List Nat => w.getD 1 0) headH
  have h2 : columnSum h H 2=10 :=
    congrArg (fun w : List Nat => w.getD 2 0) headH
  have h3 : columnSum h H 3=17 :=
    congrArg (fun w : List Nat => w.getD 3 0) headH
  have h4 : columnSum h H 4=13 :=
    congrArg (fun w : List Nat => w.getD 4 0) headH
  have h5 : columnSum h H 5=7 :=
    congrArg (fun w : List Nat => w.getD 5 0) headH
  have h6 : columnSum h H 6=11 :=
    congrArg (fun w : List Nat => w.getD 6 0) headH
  have zeroH := outer_small_no_overflow (columnSum h H) H adH (by omega)
  have exactH : H=n := by simpa only [nextWidth,zeroH,if_true] using nextH
  have upperJ : H≤J+1 := by
    rw [←nextJ]
    unfold nextWidth
    split <;> omega
  have rawJ := actual_mem_prefixPredecessors (columnSum j J) J 7
    adJ (by decide) (by omega)
  have projectedJ :=
    reuseG42HistoryOriginal[prefix_congr] (nextColumns (columnSum j J) J)
      (columnSum h H) H 7 (by omega) mapJ
  rw [projectedJ,headH] at rawJ
  have invariant :=
    Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
      (t-2) J j canJ (by omega)
  have memberJ : wordPrefix (columnSum j J) 7 ∈
      reuseG42History[filteredPredecessors] [5,7,10,17,13,7,11] := by
    apply List.mem_filter.mpr
    refine ⟨fastPrefixPredecessors_mem_iff.mpr rawJ,?_⟩
    change Agent124.Forward.Mem Agent124.FwdW3.fset
      ((wordPrefix (columnSum j J) 7).take 3)
    rw [reuseG42HistoryOriginal[take_prefix] (columnSum j J) 7 3 (by decide)]
    exact invariant.2
  have ports :
      (wordPrefix (columnSum j J) 7).getD 0 0=14 ∧
      ((wordPrefix (columnSum j J) 7).getD 6 0=8 ∨
       (wordPrefix (columnSum j J) 7).getD 6 0=17) :=
    of_decide_eq_true
      ((List.all_eq_true.mp (reuseG42History[grandparent_ports_checked]).1)
        (wordPrefix (columnSum j J) 7) memberJ)
  have j0 : columnSum j J 0=14 := ports.1
  have j6Cases : columnSum j J 6=8 ∨ columnSum j J 6=17 := ports.2
  have oneJ := OverflowNormalizationNine.outer_large_overflow
    (columnSum j J) J adJ (by omega)
  have exactJ : J+1=H := by
    simpa only [nextWidth,oneJ,show ¬(1:Nat)=0 by decide,if_false] using nextJ
  have low6H : carry (columnSum h H) 6=0 := by
    simp only [DecimalDigits.carry,h0,h1,h2,h3,h4,h5]
  have low7H : carry (columnSum h H) 7=1 := by
    change (columnSum h H 6+carry (columnSum h H) 6)/10=1
    rw [h6,low6H]
  have g6 : columnSum d n 6=2 :=
    congrArg (fun w : List Nat => w.getD 6 0) headG
  have bit7H := carry_bounded (columnSum h H) H adH.2.2.1 (H-7) (by omega)
  have emitted6H := folded_emission_no_overflow (columnSum h H) H 6
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH 6 (by omega),g6,h6,low6H,show H-1-6=H-7 by omega] at emitted6H
  have far7H : carry (columnSum h H) (H-7)=0 := by omega
  have reverse7H := (folded_carry_transition (columnSum h H) H 7
    (by omega) adH.2.2.2.1).2
  rw [far7H,show H-1-7=H-8 by omega] at reverse7H
  have bit8H := carry_bounded (columnSum h H) H adH.2.2.1 (H-8) (by omega)
  have emitted7H := folded_emission_no_overflow (columnSum h H) H 7
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH 7 (by omega),g7,low7H,show H-1-7=H-8 by omega] at emitted7H
  obtain ⟨h7,far8H⟩ := flat_sixteen
    (columnSum h H 7) (carry (columnSum h H) (H-8))
    bit8H reverse7H.symm emitted7H
  have low8H : carry (columnSum h H) 8=0 := by
    change (columnSum h H 7+carry (columnSum h H) 7)/10=0
    rw [h7,low7H]

  have bit6J := carry_bounded (columnSum j J) J adJ.2.2.1 6 (by omega)
  have bit7J := carry_bounded (columnSum j J) J adJ.2.2.1 (J-7) (by omega)
  have farCasesJ : carry (columnSum j J) (J-7)=0 ∨
      carry (columnSum j J) (J-7)=1 := by omega
  have emitted7J := reuseG42HistoryLift[growing_emission]
    (columnSum j J) J 7 adJ (by decide) (by omega) oneJ
  rw [mapJ 7 (by omega),h7,show (7:Nat)-1=6 by decide] at emitted7J
  have j6 : columnSum j J 6=17 := by
    rcases j6Cases with eight | seventeen
    · rw [eight] at emitted7J
      rcases farCasesJ with far | far <;> rw [far] at emitted7J <;> omega
    · exact seventeen
  have low7J : carry (columnSum j J) 7=1 := by
    change (columnSum j J 6+carry (columnSum j J) 6)/10=1
    rw [j6]
    omega
  have bound7J := adJ.2.2.1 7 (by omega)
  rw [j6,low7J] at emitted7J
  have hereJ : columnSum j J 7=9 ∧ carry (columnSum j J) (J-7)=0 := by
    rcases farCasesJ with far | far <;> rw [far] at emitted7J <;> omega
  have j7 := hereJ.1
  have far7J := hereJ.2
  have low8J : carry (columnSum j J) 8=1 := by
    change (columnSum j J 7+carry (columnSum j J) 7)/10=1
    rw [j7,low7J]
  have reverse7J := (folded_carry_transition (columnSum j J) J 7
    (by omega) adJ.2.2.2.1).2
  rw [far7J,j7,show J-1-7=J-8 by omega] at reverse7J
  have bit8J := carry_bounded (columnSum j J) J adJ.2.2.1 (J-8) (by omega)
  have far8J : carry (columnSum j J) (J-8)=0 := by omega
  have bound8H := adH.2.2.1 8 (by omega)
  have bit9H := carry_bounded (columnSum h H) H adH.2.2.1 (H-9) (by omega)
  have reverse8H := (folded_carry_transition (columnSum h H) H 8
    (by omega) adH.2.2.2.1).2
  rw [far8H,show H-1-8=H-9 by omega] at reverse8H
  have emitted8H := folded_emission_no_overflow (columnSum h H) H 8
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH 8 (by omega),low8H,show H-1-8=H-9 by omega] at emitted8H
  simp only [Nat.add_zero] at emitted8H
  have nextH := flat_next_pair (columnSum h H 8)
    (carry (columnSum h H) (H-9)) (columnSum d n 8)
    bound8H bit9H reverse8H.symm emitted8H g8
  have bit9J := carry_bounded (columnSum j J) J adJ.2.2.1 (J-9) (by omega)
  have reverse8J := (folded_carry_transition (columnSum j J) J 8
    (by omega) adJ.2.2.2.1).2
  rw [far8J,show J-1-8=J-9 by omega] at reverse8J
  have bound8J : columnSum j J 8≤9 := by omega
  have emitted8J := reuseG42HistoryLift[growing_emission]
    (columnSum j J) J 8 adJ (by decide) (by omega) oneJ
  rw [mapJ 8 (by omega),show (8:Nat)-1=7 by decide,j7,low8J,far8J] at emitted8J
  have triples :
      (columnSum j J 8=1 ∧ columnSum h H 8=11 ∧
        columnSum d n 8=2 ∧ carry (columnSum h H) (H-9)=0) ∨
      (columnSum j J 8=5 ∧ columnSum h H 8=15 ∧
        columnSum d n 8=11 ∧ carry (columnSum h H) (H-9)=1) := by
    rcases nextH with ⟨h8,far9,gEight⟩ | ⟨h8,far9,gEight⟩
    · have j8 : columnSum j J 8=1 := by omega
      exact Or.inl ⟨j8,h8,gEight,far9⟩
    · have j8 : columnSum j J 8=5 := by omega
      exact Or.inr ⟨j8,h8,gEight,far9⟩
  have low9J : carry (columnSum j J) 9=0 := by
    change (columnSum j J 8+carry (columnSum j J) 8)/10=0
    rcases triples with ⟨j8,_,_,_⟩ | ⟨j8,_,_,_⟩ <;> rw [j8,low8J]
  have low9H : carry (columnSum h H) 9=1 := by
    change (columnSum h H 8+carry (columnSum h H) 8)/10=1
    rcases triples with ⟨_,h8,_,_⟩ | ⟨_,h8,_,_⟩ <;> rw [h8,low8H]
  exact ⟨room,clock,headH,zeroH,exactH,oneJ,exactJ,j0,j6,j7,h7,
    low7H,far7H,low8H,far8H,low7J,far7J,low8J,far8J,triples,low9J,low9H⟩

#print axioms actual_g42_paired_history
end Direct196Overflow.COneAOneG42PairedHistory
