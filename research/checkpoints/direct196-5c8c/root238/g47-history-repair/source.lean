import P196.Direct196Overflow.COneAOneG42G47EighthLower
import P196.Direct196Overflow.COneOnePairedNine

/-!
SOURCE_ONLY_UNCOMPILED.
Zero-based coordinates. The three actual rows G/H/J are supplied by the
caller and retained literally with their two full maps and width equations.
The future R/P/current rows are also supplied, never replaced by new witnesses.
The complete existing raw/filtered G47 supplier is reused; no inverse,
invariant, orbit, or scalar enumeration is performed in this module.
The J7=10 alternative is excluded only by the SAME next H8 emission.
The result neither excludes G47 nor asserts an all-nine suffix.
-/
namespace Direct196Overflow.COneAOneG47PairedHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneOnePairedNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

macro "reuseG47History[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.COneAOneG42G47EighthLower
  let space := `Direct196Overflow.COneAOneG42G47EighthLower
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseG47HistoryOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let space := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "reuseG47HistoryLift[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.EighthBoundaryLift
  let space := `Direct196Overflow.EighthBoundaryLift
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

/-!
SOURCE_ONLY_UNCOMPILED.
Nat consequences used only for the SAME G47 -> R -> P -> current history.
The J7=10 local alternative is retained in growing_seven_state and is
excluded only after the SAME next H8 coefficient is constrained.
No finite inverse, orbit, or scalar enumeration is performed.
-/

private theorem flat_sixteen_state
    (x b : Nat) (bit : b≤1)
    (reflected : (x+b)/10=0)
    (emitted : 16=(x+1)%10+(x+b)%10) :
    x=7 ∧ b=1 := by
  have upper : x≤9 := by omega
  have notNine : x≠9 := by
    intro atNine
    subst x
    omega
  omega

private theorem flat_two_eleven_state
    (x b out : Nat) (bounded : x≤18) (bit : b≤1)
    (reflected : (x+b)/10=1)
    (emitted : out=x%10+(x+b)%10)
    (outCases : out=2 ∨ out=11) :
    (x=11 ∧ b=0 ∧ out=2) ∨ (x=15 ∧ b=1 ∧ out=11) := by
  have bitCases : b=0 ∨ b=1 := by omega
  rcases outCases with two | eleven
  · rw [two] at emitted
    rcases bitCases with zero | one
    · rw [zero] at reflected emitted
      left
      omega
    · rw [one] at reflected emitted
      omega
  · rw [eleven] at emitted
    rcases bitCases with zero | one
    · rw [zero] at reflected emitted
      omega
    · rw [one] at reflected emitted
      right
      omega

private theorem growing_seven_state
    (v x c low high nextHigh nextLow : Nat)
    (previous : v=6 ∨ v=15)
    (xBound : x≤18) (cBound : c≤1)
    (highBound : high≤1) (nextHighBound : nextHigh≤1)
    (before : low=(v+c)/10)
    (ordinary : nextLow=(x+low)/10)
    (reflected : high=(x+nextHigh)/10)
    (emitted : 7=(x+low)%10+(v+high)%10) :
    (x=1 ∧ nextLow=0 ∧ high=0) ∨
    (x=10 ∧ nextLow=1 ∧ high=1) := by
  have highCases : high=0 ∨ high=1 := by omega
  rcases previous with six | fifteen
  · subst v
    have lowZero : low=0 := by omega
    rw [lowZero] at ordinary emitted
    simp only [Nat.add_zero] at ordinary emitted
    rcases highCases with highZero | highOne
    · left
      rw [highZero] at reflected emitted
      omega
    · right
      rw [highOne] at reflected emitted
      omega
  · subst v
    have lowOne : low=1 := by omega
    rw [lowOne] at ordinary emitted
    rcases highCases with highZero | highOne
    · left
      rw [highZero] at reflected emitted
      omega
    · right
      rw [highOne] at reflected emitted
      omega

private theorem growing_after_seven_state
    (x low oldHigh y high lastHigh out : Nat)
    (sourceHere :
      (x=1 ∧ low=0 ∧ oldHigh=0) ∨
      (x=10 ∧ low=1 ∧ oldHigh=1))
    (yBound : y≤18) (highBound : high≤1) (lastHighBound : lastHigh≤1)
    (reflected : high=(y+lastHigh)/10)
    (outCases : out=11 ∨ out=15)
    (emitted : out=(y+low)%10+(x+high)%10) :
    x=1 ∧ low=0 ∧ oldHigh=0 ∧ y=9 ∧ high=1 ∧ lastHigh=1 ∧ out=11 := by
  have highCases : high=0 ∨ high=1 := by omega
  rcases sourceHere with firstCase | secondCase
  · rw [firstCase.1,firstCase.2.1] at emitted
    simp only [Nat.add_zero] at emitted
    rcases highCases with highZero | highOne
    · rw [highZero] at reflected emitted
      omega
    · rw [highOne] at reflected emitted
      omega
  · rw [secondCase.1,secondCase.2.1] at emitted
    rcases highCases with highZero | highOne
    · rw [highZero] at reflected emitted
      omega
    · rw [highOne] at reflected emitted
      omega

private theorem next_output_at_least_three
    (h b z k l out : Nat)
    (bBit : b≤1) (kBit : k≤1) (lBit : l≤1)
    (reverseH : (h+b)/10=0)
    (emittedG : z=(h+1)%10+(h+b)%10)
    (reverseG : k=(z+l)/10)
    (emittedR : out=z%10+(2+k)%10) : 3≤out := by
  have hBound : h≤9 := by omega
  by_cases last : h=9
  · subst h
    have zero : b=0 := by omega
    rw [zero] at emittedG
    have zNine : z=9 := by omega
    rw [zNine] at emittedR
    omega
  · have hSmall : h≤8 := by omega
    have exactZ : z=2*h+1+b := by omega
    have zBounds : 1≤z ∧ z≤18 := by omega
    by_cases small : z≤9
    · have lowMod : z%10=z := Nat.mod_eq_of_lt (by omega)
      have nextMod : (2+k)%10=2+k := Nat.mod_eq_of_lt (by omega)
      rw [lowMod,nextMod] at emittedR
      omega
    · have kOne : k=1 := by omega
      rw [kOne] at emittedR
      omega

def G47PairedHistoryAt (t n H J : Nat) (d h j : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  Canonical (orbit 196 (t-1)) h H ∧
  Canonical (orbit 196 (t-2)) j J ∧
  nextWidth (columnSum h H) H=n ∧ nextWidth (columnSum j J) J=H ∧
  (∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k) ∧
  (∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k) ∧
  wordPrefix (columnSum d n) 7=[10,15,1,16,16,16,11] ∧
  13≤n ∧ 19≤t ∧
  wordPrefix (columnSum h H) 7=[5,7,10,17,17,17,15] ∧
  carry (columnSum h H) H=0 ∧ H=n ∧
  carry (columnSum j J) J=1 ∧ J+1=H ∧
  columnSum j J 0=14 ∧
  ((columnSum j J 6=6 ∧ carry (columnSum j J) 7=0) ∨
   (columnSum j J 6=15 ∧ carry (columnSum j J) 7=1)) ∧
  columnSum j J 7=1 ∧ columnSum j J 8=9 ∧
  columnSum h H 7=7 ∧ columnSum h H 8=11 ∧
  columnSum d n 7=16 ∧ columnSum d n 8=2 ∧
  carry (columnSum h H) 7=1 ∧ carry (columnSum h H) (H-7)=0 ∧
  carry (columnSum h H) 8=0 ∧ carry (columnSum h H) (H-8)=1 ∧
  carry (columnSum h H) 9=1 ∧ carry (columnSum h H) (H-9)=0 ∧
  carry (columnSum j J) 8=0 ∧ carry (columnSum j J) (J-7)=0 ∧
  carry (columnSum j J) (J-8)=1 ∧
  carry (columnSum j J) 9=0 ∧ carry (columnSum j J) (J-9)=1 ∧
  carry (columnSum d n) 7=1 ∧ carry (columnSum d n) 8=1 ∧
  carry (columnSum d n) 9=0 ∧ carry (columnSum d n) (n-7)=1 ∧
  carry (columnSum d n) (n-8)=0

theorem actual_g47_paired_history
    (t n H J : Nat) (d h j : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,16,16,11])
    (nextH : nextWidth (columnSum h H) H=n)
    (nextJ : nextWidth (columnSum j J) J=H)
    (mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)
    (mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)
    (g7 : columnSum d n 7=16)
    (g8 : columnSum d n 8=2 ∨ columnSum d n 8=11) :
    G47PairedHistoryAt t n H J d h j := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique canG canU
  have three : 3≤n := by omega
  have adG := canonical_admissible _ _ _ canG
  have adH := canonical_admissible _ _ _ canH
  have adJ := canonical_admissible _ _ _ canJ
  have room : 13≤n :=
    reuseG47History[room_of_head] true n (columnSum d n) three adG headG
  have clock : 19≤t := by omega
  have upperH : n≤H+1 := by
    rw [←nextH]
    unfold nextWidth
    split <;> omega
  have rawH := actual_mem_prefixPredecessors (columnSum h H) H 7
    adH (by decide) (by omega)
  have projectedH :=
    reuseG47HistoryOriginal[prefix_congr] (nextColumns (columnSum h H) H)
      (columnSum d n) n 7 (by omega) mapH
  rw [projectedH,headG] at rawH
  have headH := reuseG47History[raw_parent] true
    (wordPrefix (columnSum h H) 7) (fastPrefixPredecessors_mem_iff.mpr rawH)
  change wordPrefix (columnSum h H) 7=[5,7,10,17,17,17,15] at headH
  have h0 : columnSum h H 0=5 :=
    congrArg (fun w : List Nat => w.getD 0 0) headH
  have h1 : columnSum h H 1=7 :=
    congrArg (fun w : List Nat => w.getD 1 0) headH
  have h2 : columnSum h H 2=10 :=
    congrArg (fun w : List Nat => w.getD 2 0) headH
  have h3 : columnSum h H 3=17 :=
    congrArg (fun w : List Nat => w.getD 3 0) headH
  have h4 : columnSum h H 4=17 :=
    congrArg (fun w : List Nat => w.getD 4 0) headH
  have h5 : columnSum h H 5=17 :=
    congrArg (fun w : List Nat => w.getD 5 0) headH
  have h6 : columnSum h H 6=15 :=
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
    reuseG47HistoryOriginal[prefix_congr] (nextColumns (columnSum j J) J)
      (columnSum h H) H 7 (by omega) mapJ
  rw [projectedJ,headH] at rawJ
  have invariant :=
    Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
      (t-2) J j canJ (by omega)
  have memberJ : wordPrefix (columnSum j J) 7 ∈
      reuseG47History[filteredPredecessors] [5,7,10,17,17,17,15] := by
    apply List.mem_filter.mpr
    refine ⟨fastPrefixPredecessors_mem_iff.mpr rawJ,?_⟩
    change Agent124.Forward.Mem Agent124.FwdW3.fset
      ((wordPrefix (columnSum j J) 7).take 3)
    rw [reuseG47HistoryOriginal[take_prefix] (columnSum j J) 7 3 (by decide)]
    exact invariant.2
  have ports :
      (wordPrefix (columnSum j J) 7).getD 0 0=14 ∧
      ((wordPrefix (columnSum j J) 7).getD 6 0=6 ∨
       (wordPrefix (columnSum j J) 7).getD 6 0=15) :=
    of_decide_eq_true
      ((List.all_eq_true.mp (reuseG47History[grandparent_ports_checked]).2)
        (wordPrefix (columnSum j J) 7) memberJ)
  have j0 : columnSum j J 0=14 := ports.1
  have j6Cases : columnSum j J 6=6 ∨ columnSum j J 6=15 := ports.2
  have oneJ := OverflowNormalizationNine.outer_large_overflow
    (columnSum j J) J adJ (by omega)
  have exactJ : J+1=H := by
    simpa only [nextWidth,oneJ,show ¬(1:Nat)=0 by decide,if_false] using nextJ
  have low6H : carry (columnSum h H) 6=1 := by
    simp only [DecimalDigits.carry,h0,h1,h2,h3,h4,h5]
  have low7H : carry (columnSum h H) 7=1 := by
    change (columnSum h H 6+carry (columnSum h H) 6)/10=1
    rw [h6,low6H]
  have g6 : columnSum d n 6=11 :=
    congrArg (fun w : List Nat => w.getD 6 0) headG
  have far7BitH := carry_bounded (columnSum h H) H adH.2.2.1 (H-7) (by omega)
  have emitted6H := folded_emission_no_overflow (columnSum h H) H 6
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH 6 (by omega),g6,h6,low6H,show H-1-6=H-7 by omega] at emitted6H
  have far7H : carry (columnSum h H) (H-7)=0 := by omega
  have reverse7H := (folded_carry_transition (columnSum h H) H 7
    (by omega) adH.2.2.2.1).2
  rw [far7H,show H-1-7=H-8 by omega] at reverse7H
  have far8BitH := carry_bounded (columnSum h H) H adH.2.2.1 (H-8) (by omega)
  have emitted7H := folded_emission_no_overflow (columnSum h H) H 7
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH 7 (by omega),g7,low7H,show H-1-7=H-8 by omega] at emitted7H
  obtain ⟨hSeven,far8H⟩ := flat_sixteen_state (columnSum h H 7)
    (carry (columnSum h H) (H-8)) far8BitH reverse7H.symm emitted7H
  have low8H : carry (columnSum h H) 8=0 := by
    change (columnSum h H 7+carry (columnSum h H) 7)/10=0
    rw [hSeven,low7H]
  have reverse8H := (folded_carry_transition (columnSum h H) H 8
    (by omega) adH.2.2.2.1).2
  rw [far8H,show H-1-8=H-9 by omega] at reverse8H
  have far9BitH := carry_bounded (columnSum h H) H adH.2.2.1 (H-9) (by omega)
  have emitted8H := folded_emission_no_overflow (columnSum h H) H 8
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH 8 (by omega),low8H,show H-1-8=H-9 by omega] at emitted8H
  simp only [Nat.add_zero] at emitted8H
  have hNextCases := flat_two_eleven_state (columnSum h H 8)
    (carry (columnSum h H) (H-9)) (columnSum d n 8)
    (adH.2.2.1 8 (by omega)) far9BitH reverse8H.symm emitted8H g8
  have hEightCases : columnSum h H 8=11 ∨ columnSum h H 8=15 := by
    rcases hNextCases with firstCase | secondCase <;> omega

  have low6BitJ := carry_bounded (columnSum j J) J adJ.2.2.1 6 (by omega)
  have far7BitJ := carry_bounded (columnSum j J) J adJ.2.2.1 (J-7) (by omega)
  have far8BitJ := carry_bounded (columnSum j J) J adJ.2.2.1 (J-8) (by omega)
  have far9BitJ := carry_bounded (columnSum j J) J adJ.2.2.1 (J-9) (by omega)
  have beforeJ := (folded_carry_transition (columnSum j J) J 6
    (by omega) adJ.2.2.2.1).1
  have ordinary7J := (folded_carry_transition (columnSum j J) J 7
    (by omega) adJ.2.2.2.1).1
  have reverse7J := (folded_carry_transition (columnSum j J) J 7
    (by omega) adJ.2.2.2.1).2
  rw [show J-1-7=J-8 by omega] at reverse7J
  have emitted7J := reuseG47HistoryLift[growing_emission]
    (columnSum j J) J 7 adJ (by decide) (by omega) oneJ
  rw [mapJ 7 (by omega),hSeven,show (7:Nat)-1=6 by decide] at emitted7J
  have jSevenCases := growing_seven_state
    (columnSum j J 6) (columnSum j J 7) (carry (columnSum j J) 6)
    (carry (columnSum j J) 7) (carry (columnSum j J) (J-7))
    (carry (columnSum j J) (J-8)) (carry (columnSum j J) 8)
    j6Cases (adJ.2.2.1 7 (by omega)) low6BitJ far7BitJ far8BitJ
    beforeJ ordinary7J reverse7J emitted7J
  have reverse8J := (folded_carry_transition (columnSum j J) J 8
    (by omega) adJ.2.2.2.1).2
  rw [show J-1-8=J-9 by omega] at reverse8J
  have emitted8J := reuseG47HistoryLift[growing_emission]
    (columnSum j J) J 8 adJ (by decide) (by omega) oneJ
  rw [mapJ 8 (by omega),show (8:Nat)-1=7 by decide] at emitted8J
  obtain ⟨jSeven,jLowEight,jFarSeven,jEight,jFarEight,jFarNine,hEight⟩ :=
    growing_after_seven_state
      (columnSum j J 7) (carry (columnSum j J) 8)
      (carry (columnSum j J) (J-7)) (columnSum j J 8)
      (carry (columnSum j J) (J-8)) (carry (columnSum j J) (J-9))
      (columnSum h H 8) jSevenCases (adJ.2.2.1 8 (by omega))
      far8BitJ far9BitJ reverse8J hEightCases emitted8J
  have far9H : carry (columnSum h H) (H-9)=0 := by
    rcases hNextCases with firstCase | secondCase <;> omega
  have gEight : columnSum d n 8=2 := by
    rcases hNextCases with firstCase | secondCase <;> omega
  have low9H : carry (columnSum h H) 9=1 := by
    change (columnSum h H 8+carry (columnSum h H) 8)/10=1
    rw [hEight,low8H]
  have jLowNine : carry (columnSum j J) 9=0 := by
    change (columnSum j J 8+carry (columnSum j J) 8)/10=0
    rw [jEight,jLowEight]
  have jSixCuts :
      (columnSum j J 6=6 ∧ carry (columnSum j J) 7=0) ∨
      (columnSum j J 6=15 ∧ carry (columnSum j J) 7=1) := by
    rcases j6Cases with six | fifteen
    · left
      refine ⟨six,?_⟩
      change (columnSum j J 6+carry (columnSum j J) 6)/10=0
      rw [six]
      omega
    · right
      refine ⟨fifteen,?_⟩
      change (columnSum j J 6+carry (columnSum j J) 6)/10=1
      rw [fifteen]
      omega

  have g0 : columnSum d n 0=10 :=
    congrArg (fun w : List Nat => w.getD 0 0) headG
  have g1 : columnSum d n 1=15 :=
    congrArg (fun w : List Nat => w.getD 1 0) headG
  have g2 : columnSum d n 2=1 :=
    congrArg (fun w : List Nat => w.getD 2 0) headG
  have g3 : columnSum d n 3=16 :=
    congrArg (fun w : List Nat => w.getD 3 0) headG
  have g4 : columnSum d n 4=16 :=
    congrArg (fun w : List Nat => w.getD 4 0) headG
  have g5 : columnSum d n 5=16 :=
    congrArg (fun w : List Nat => w.getD 5 0) headG
  have gLowSeven : carry (columnSum d n) 7=1 := by
    simp only [DecimalDigits.carry,g0,g1,g2,g3,g4,g5,g6]
  have gLowEight : carry (columnSum d n) 8=1 := by
    change (columnSum d n 7+carry (columnSum d n) 7)/10=1
    rw [g7,gLowSeven]
  have gLowNine : carry (columnSum d n) 9=0 := by
    change (columnSum d n 8+carry (columnSum d n) 8)/10=0
    rw [gEight,gLowEight]
  have gFarNineBit := carry_bounded (columnSum d n) n adG.2.2.1 (n-9) (by omega)
  have reverse8G := (folded_carry_transition (columnSum d n) n 8
    (by omega) adG.2.2.2.1).2
  rw [gEight,show n-1-8=n-9 by omega] at reverse8G
  have gFarEight : carry (columnSum d n) (n-8)=0 := by omega
  have reverse7G := (folded_carry_transition (columnSum d n) n 7
    (by omega) adG.2.2.2.1).2
  rw [g7,show n-1-7=n-8 by omega,gFarEight] at reverse7G
  have gFarSeven : carry (columnSum d n) (n-7)=1 := by omega
  exact ⟨canG,canH,canJ,nextH,nextJ,mapH,mapJ,headG,room,clock,headH,
    zeroH,exactH,oneJ,exactJ,j0,jSixCuts,jSeven,jEight,hSeven,hEight,
    g7,gEight,low7H,far7H,low8H,far8H,low9H,far9H,
    jLowEight,jFarSeven,jFarEight,jLowNine,jFarNine,
    gLowSeven,gLowEight,gLowNine,gFarSeven,gFarEight⟩

theorem actual_g47_paired_successor
    (t n H J : Nat) (d h j r p current : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,16,16,11])
    (nextH : nextWidth (columnSum h H) H=n)
    (nextJ : nextWidth (columnSum j J) J=H)
    (mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)
    (mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)
    (adR : Admissible (n+1) r) (adP : Admissible (n+1) p)
    (zeroR : carry r (n+1)=0) (zeroP : carry p (n+1)=0)
    (mapG : ∀ k,k<n+1 → nextColumns (columnSum d n) n k=r k)
    (mapR : ∀ k,k<n+1 → nextColumns r (n+1) k=p k)
    (mapP : ∀ k,k<n+1 → nextColumns p (n+1) k=current k)
    (cut : OneZeroCut (n+1) 7 r p) (nine : r 7=9) :
    G47PairedHistoryAt t n H J d h j ∧
    r 8=9 ∧ p 7=9 ∧ p 8=9 ∧ OneZeroCut (n+1) 9 r p ∧
    (r 9=3 ∨ r 9=4 ∨ r 9=9) := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique canG canU
  have three : 3≤n := by omega
  have adG := canonical_admissible _ _ _ canG
  have room : 13≤n :=
    reuseG47History[room_of_head] true n (columnSum d n) three adG headG
  have g0 : columnSum d n 0=10 :=
    congrArg (fun w : List Nat => w.getD 0 0) headG
  have g6 : columnSum d n 6=11 :=
    congrArg (fun w : List Nat => w.getD 6 0) headG
  have growingG := OverflowNormalizationNine.outer_large_overflow
    (columnSum d n) n adG (by omega)
  have lowerG :=
    Direct196Overflow.COneAOneG42G47EighthLower.actual_g47_eighth_lower
      t n d canG headG
  obtain ⟨rEight,pSeven,pEight,cutNine,gSevenCases,gEightCases⟩ :=
    growing_paired_nine_advance n 7 (columnSum d n) r p current
      (by decide) (by omega) adG adR adP growingG zeroR zeroP
      mapG mapR mapP cut (Or.inr g6) nine
  have gSeven : columnSum d n 7=16 := by omega
  have history := actual_g47_paired_history t n H J d h j
    canG canH canJ headG nextH nextJ mapH mapJ gSeven gEightCases
  have retained := history
  rcases retained with
    ⟨_canG,_canH,_canJ,_nextH,_nextJ,_mapH,_mapJ,_headG,_room,_clock,
      _headH,zeroH,exactH,_oneJ,_exactJ,_j0,_jSixCuts,_jSeven,_jEight,
      _hSeven,_hEight,_gSeven,gEight,_low7H,_far7H,_low8H,_far8H,
      low9H,far9H,_jLowEight,_jFarSeven,_jFarEight,_jLowNine,_jFarNine,
      _gLowSeven,_gLowEight,gLowNine,_gFarSeven,_gFarEight⟩
  have adH := canonical_admissible _ _ _ canH
  have reverse9H := (folded_carry_transition (columnSum h H) H 9
    (by omega) adH.2.2.2.1).2
  rw [far9H,show H-1-9=H-10 by omega] at reverse9H
  have emitted9H := folded_emission_no_overflow (columnSum h H) H 9
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH 9 (by omega),low9H,show H-1-9=H-10 by omega] at emitted9H
  have reverse9G := (folded_carry_transition (columnSum d n) n 9
    (by omega) adG.2.2.2.1).2
  rw [show n-1-9=n-10 by omega] at reverse9G
  have emitted9G := reuseG47HistoryLift[growing_emission]
    (columnSum d n) n 9 adG (by decide) (by omega) growingG
  rw [mapG 9 (by omega),gLowNine,show (9:Nat)-1=8 by decide,gEight] at emitted9G
  simp only [Nat.add_zero] at emitted9G
  have rLower := next_output_at_least_three
    (columnSum h H 9) (carry (columnSum h H) (H-10))
    (columnSum d n 9) (carry (columnSum d n) (n-9))
    (carry (columnSum d n) (n-10)) (r 9)
    (carry_bounded (columnSum h H) H adH.2.2.1 (H-10) (by omega))
    (carry_bounded (columnSum d n) n adG.2.2.1 (n-9) (by omega))
    (carry_bounded (columnSum d n) n adG.2.2.1 (n-10) (by omega))
    reverse9H.symm emitted9H reverse9G emitted9G
  have rAlternatives := (one_zero_cut_advance (n+1) 9 r p current
    (by omega) adR adP zeroR zeroP mapR mapP cutNine).1
  have rCases : r 9=3 ∨ r 9=4 ∨ r 9=9 := by omega
  exact ⟨history,rEight,pSeven,pEight,cutNine,rCases⟩

#print axioms G47PairedHistoryAt
#print axioms actual_g47_paired_history
#print axioms actual_g47_paired_successor
end Direct196Overflow.COneAOneG47PairedHistory
