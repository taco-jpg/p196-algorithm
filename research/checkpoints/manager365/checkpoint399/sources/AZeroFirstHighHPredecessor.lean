import P196.Direct196Overflow.AZeroFirstHighCenterBoundary
import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Agent104P620Witness.PalindromeBridge
import P196.Direct196Overflow.FirstHitClock105

/-!
The retained canonical H row has outer column sixteen. Its SAME earlier
ordinary196 row therefore has the same width and ending carry zero:
the target's leading digit is greater than one, so the authenticated
no-overflow theorem applies to the genuine preceding step.
At the retained first-high even center, the full previous row must have
center 8 or18 and a correlated adjacent coefficient/carry equation.
No independent predecessor or inlet is selected. Both center values
remain, and no original196 occurrence or global A exclusion is claimed.
This partial contains the actual-history supplier and its center consumer.
-/
namespace Direct196Overflow.AZeroFirstHighHPredecessor
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroUniformFirstHigh
open Direct196Overflow.AZeroFirstHighCenterBoundary
open Direct196Overflow.AZeroZeroResetExitConsumers
open Direct196Overflow.AZeroLowNineTransfer
open Direct196Overflow.AZeroHighSevenTransfer
open Direct196Overflow.AZeroHighZeroControl
open Direct196Overflow.AZeroTwelveHighTransfer
open Direct196Overflow.AZeroOneLowTransfer
open Direct196Overflow.AZeroInitialZeroFirstHit
set_option autoImplicit false
set_option Elab.async false

/-- A full actual earlier canonical row, with both digit and column maps.
The outer eight and its two zero cuts are derived from the same image. -/
def HPreviousHistory (t N : Nat) (h p : Nat → Nat) : Prop :=
  Canonical (orbit 196 (t-5)) p (N-1) ∧
  Canonical (orbit 196 (t-4)) h (N-1) ∧
  columnSum h (N-1) 0=16 ∧
  carry (columnSum p (N-1)) (N-1)=0 ∧
  (∀ i, i<N-1 → output (columnSum p (N-1)) i=h i) ∧
  (∀ i, i<N-1 →
    nextColumns (columnSum p (N-1)) (N-1) i=columnSum h (N-1) i) ∧
  Admissible (N-1) (columnSum p (N-1)) ∧
  Accepts (N-1) (columnSum p (N-1)) (actualState (N-1) (columnSum p (N-1))) ∧
  Terminal (actualState (N-1) (columnSum p (N-1)) ((N-1)/2))
    (inputCenter (N-1) (columnSum p (N-1))) ∧
  columnSum p (N-1) 0=8 ∧
  carry (columnSum p (N-1)) 1=0 ∧
  carry (columnSum p (N-1)) ((N-1)-1)=0

/-- The predecessor is supplied by the already public previous_columns
theorem at the SAME t-4 target. No arbitrary image witness is used. -/
theorem actual_h_previous_history
    (t N m : Nat) (f g h : Nat → Nat)
    (ht : 5≤t) (history : SelectedResetHistory t N m f g h) :
    ∃ p : Nat → Nat, HPreviousHistory t N h p := by
  obtain ⟨_gcan,_gend,_gprefix,hcan,_hend,hprefix,_maps⟩ := history
  have head : columnSum h (N-1) 0=16 := by
    simpa using Direct196Overflow.ZeroGapBWhole.prefix_value
      (columnSum h (N-1)) (m+3) ([16] ++ List.replicate (m+2) 9)
      hprefix 0 (by omega)
  have digitZero := hcan.2.1 0 hcan.1
  have leading : 1<h ((N-1)-1) := by
    have headDigits := head
    change h 0+h ((N-1)-1)=16 at headDigits
    omega
  obtain ⟨p,K,pcan,width,map⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns
      (t-4) (N-1) h (by omega) hcan
  rw [show (t-4)-1=t-5 by omega] at pcan
  have time : (t-5)+1=t-4 := by omega
  have stepEq : step (orbit 196 (t-5))=orbit 196 (t-4) := by
    change orbit 196 ((t-5)+1)=orbit 196 (t-4)
    rw [time]
  have noOverflow :=
    SevenColumnKernel.PalindromeBridge.no_overflow_of_target_leading_gt_one
      pcan hcan stepEq leading
  have sameWidth : K=N-1 := by
    simpa only [nextWidth,noOverflow,if_pos rfl] using width
  subst K
  have nextCanonical :
      Canonical (orbit 196 (t-4)) (output (columnSum p (N-1))) (N-1) := by
    rw [← stepEq]
    exact canonical_next_no_overflow _ _ _ pcan noOverflow
  have sameDigits :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique nextCanonical hcan).2
  let q := columnSum p (N-1)
  have admissible : Admissible (N-1) q := NormalizationBridge.canonical_admissible _ _ _ pcan
  have zeroRoom : 0<N-1 := admissible.1
  have transition := actual_transition_full (N-1) q admissible 0 zeroRoom
  have emitted := (actual_emit_full (N-1) q admissible 0 zeroRoom).trans
    ((map 0 zeroRoom).trans head)
  have outerQuotient := transition.2.2.2.1
  change (q 0+carry q ((N-1)-1))/10=carry q (N-1) at outerQuotient
  change carry q (N-1)=0 at noOverflow
  rw [noOverflow] at outerQuotient
  have cap := admissible.2.2.1 0 zeroRoom
  have bit := carry_bounded q (N-1) admissible.2.2.1 ((N-1)-1) (by omega)
  have overflow : (actualState (N-1) q 0).overflow=0 := noOverflow
  simp only [emit,overflow,if_pos rfl] at emitted
  change (q 0+carry q 0)%10+(q 0+carry q ((N-1)-1))%10=16 at emitted
  simp only [carry,Nat.add_zero] at emitted
  have eight : q 0=8 := by omega
  have reflectedZero : carry q ((N-1)-1)=0 := by omega
  have firstZero : carry q 1=0 := by simp only [carry,eight,Nat.add_zero,Nat.reduceDiv]
  exact ⟨p,pcan,hcan,head,noOverflow,sameDigits,map,admissible,
    actual_accepts _ _ admissible,actual_terminal _ _ admissible,
    eight,firstZero,reflectedZero⟩

/-- Complete genuine predecessor-center restrictions. All bits are
literal carries of the SAME previous row; the compact adjacent equation
retains every surviving correlated value instead of choosing an alias. -/
def HCenterPreviousAt (N k : Nat) (p h : Nat → Nat) : Prop :=
  N=2*(k+1) ∧
  Admissible (N-1) p ∧ carry p (N-1)=0 ∧
  (∀ i, i<N-1 → nextColumns p (N-1) i=h i) ∧
  Accepts (N-1) p (actualState (N-1) p) ∧
  Terminal (actualState (N-1) p ((N-1)/2)) (inputCenter (N-1) p) ∧
  carry p k=1 ∧ carry p (k+1)≤1 ∧
  p k=8+10*carry p (k+1) ∧
  inputCenter (N-1) p=some (8+10*carry p (k+1)) ∧
  10≤p (k-1) ∧ carry p (k-1)≤1 ∧
  2*p (k-1)+carry p (k-1)+carry p (k+1)=25+9*carry h k ∧
  p (k+1)=p (k-1) ∧ carry p (k+2)=1 ∧
  Ports (actualState (N-1) p (k-1)) 0 (carry p (k-1)) 1 ∧
  Ports (actualState (N-1) p k) 0 1 (carry p (k+1)) ∧
  Ports (actualState (N-1) p (k+1)) 0 (carry p (k+1)) 1

/-- Consume the full supplied H center against the actual earlier
nongrowing row. The output map is evaluated only inside its true width. -/
theorem actual_h_center_previous
    (N k : Nat) (p h g f e d : Nat → Nat)
    (admissible : Admissible (N-1) p)
    (noOverflow : carry p (N-1)=0)
    (map : ∀ i, i<N-1 → nextColumns p (N-1) i=h i)
    (positive : 0<k)
    (given : FirstHighEvenCenterAt N k h g f e d) :
    HCenterPreviousAt N k p h := by
  obtain ⟨center,_four,_hcenter,_gcenter,_fcenter,_ecenter,_dcenter,
    h18,aBound,_hnext,hPrior,_rest⟩ := given
  have currentRoom : k<N-1 := by omega
  have previousRoom : k-1<N-1 := by omega
  have nextRoom : k+1<N-1 := by omega
  have previousJoin : k-1+1=k := by omega
  have inner : (N-1)-(k+1)=k := by omega
  have previousInner : (N-1)-k=k+1 := by omega
  have previousOuter : (N-1)-(k-1)=k+2 := by omega
  have currentCap := admissible.2.2.1 k currentRoom
  have currentEven := admissible.2.2.2.2 k currentRoom (by omega)
  have currentBit := carry_bounded p (N-1) admissible.2.2.1 k (by omega)
  have nextBit := carry_bounded p (N-1) admissible.2.2.1 (k+1) (by omega)
  have currentQuotient : carry p (k+1)=(p k+carry p k)/10 := rfl
  have currentEmit := (actual_emit_full (N-1) p admissible k currentRoom).trans
    ((map k currentRoom).trans h18)
  have overflow : (actualState (N-1) p k).overflow=0 := noOverflow
  simp only [emit,overflow,if_pos rfl] at currentEmit
  change (p k+carry p k)%10+(p k+carry p ((N-1)-(k+1)))%10=18 at currentEmit
  rw [inner] at currentEmit
  have one : carry p k=1 := by omega
  have centerValue : p k=8+10*carry p (k+1) := by omega
  have previousCap := admissible.2.2.1 (k-1) previousRoom
  have previousBit := carry_bounded p (N-1) admissible.2.2.1 (k-1) (by omega)
  have previousQuotient :
      carry p ((k-1)+1)=(p (k-1)+carry p (k-1))/10 := rfl
  rw [previousJoin,one] at previousQuotient
  have previousEmit :=
    (actual_emit_full (N-1) p admissible (k-1) previousRoom).trans
      ((map (k-1) previousRoom).trans hPrior)
  have previousOverflow : (actualState (N-1) p (k-1)).overflow=0 := noOverflow
  simp only [emit,previousOverflow,if_pos rfl] at previousEmit
  change (p (k-1)+carry p (k-1))%10+
    (p (k-1)+carry p ((N-1)-((k-1)+1)))%10=5+9*carry h k at previousEmit
  rw [previousJoin,previousInner] at previousEmit
  have previousLarge : 10≤p (k-1) := by omega
  have adjacent :
      2*p (k-1)+carry p (k-1)+carry p (k+1)=25+9*carry h k := by omega
  have reflected := admissible.2.2.2.1 (k+1) nextRoom
  have reflectedIndex : (N-1)-1-(k+1)=k-1 := by omega
  rw [reflectedIndex] at reflected
  have nextQuotient :
      carry p ((k+1)+1)=(p (k+1)+carry p (k+1))/10 := rfl
  have nextJoin : k+1+1=k+2 := by omega
  rw [nextJoin] at nextQuotient
  have nextOne : carry p (k+2)=1 := by omega
  have priorPorts : Ports (actualState (N-1) p (k-1)) 0 (carry p (k-1)) 1 := by
    refine ⟨noOverflow,rfl,?_⟩
    change carry p ((N-1)-(k-1))=1
    rw [previousOuter,nextOne]
  have currentPorts : Ports (actualState (N-1) p k) 0 1 (carry p (k+1)) := by
    refine ⟨noOverflow,one,?_⟩
    change carry p ((N-1)-k)=carry p (k+1)
    rw [previousInner]
  have nextPorts : Ports (actualState (N-1) p (k+1)) 0 (carry p (k+1)) 1 := by
    refine ⟨noOverflow,rfl,?_⟩
    change carry p ((N-1)-(k+1))=1
    rw [inner,one]
  have oddWidth : (N-1)%2=1 := by omega
  have half : (N-1)/2=k := by omega
  have actualCenter : inputCenter (N-1) p=some (8+10*carry p (k+1)) := by
    simp only [inputCenter,oddWidth,Nat.one_ne_zero,if_false,half,centerValue]
  exact ⟨center,admissible,noOverflow,map,actual_accepts _ _ admissible,
    actual_terminal _ _ admissible,one,nextBit,centerValue,actualCenter,
    previousLarge,previousBit,adjacent,reflected,nextOne,priorPorts,currentPorts,nextPorts⟩


/- The original-history attachment below extends the preceding partial.
All its four declarations remain literal. -/

/-- Whole first-high post record first, with the SAME g/h rows and their
actual canonical predecessor. The center implication applies to the
existing supplied first-high witness; no new center occurrence is assumed. -/
def FirstHighHPreviousData (t L m : Nat) (d e f : Nat → Nat) : Prop :=
  FirstHighPostResetData t L m d e f ∧
  ∃ g h p : Nat → Nat,
    SelectedResetHistory t (L-1) m f g h ∧
    SuffixOutcome (L-1) (m+5)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L) ∧
    FirstHighPostAt (L-1) (m+6)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L) ∧
    HPreviousHistory t (L-1) h p ∧
    (∀ k : Nat,
      FirstHighEvenCenterAt (L-1) k
        (columnSum h ((L-1)-1)) (columnSum g (L-1))
        (columnSum f (L-1)) (columnSum e L) (columnSum d L) →
      HCenterPreviousAt (L-1) k
        (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1)))

theorem actual_supplied_h_previous_data
    (t L m : Nat) (d e f : Nat → Nat)
    (ht : 5≤t)
    (given : FirstHighPostResetData t L m d e f) :
    FirstHighHPreviousData t L m d e f := by
  obtain ⟨_old,g,h,history,outcome,post⟩ := given
  obtain ⟨p,previous⟩ := actual_h_previous_history t (L-1) m f g h ht history
  refine ⟨given,g,h,p,history,outcome,post,previous,?_⟩
  intro k center
  obtain ⟨_pcan,_hcan,head,noOverflow,_digits,map,admissible,_rest⟩ := previous
  have value : columnSum h ((L-1)-1) k=18 := by
    obtain ⟨_eq,_four,_hc,_gc,_fc,_ec,_dc,current,_rest⟩ := center
    exact current
  have positive : 0<k := by
    by_cases zero : k=0
    · rw [zero] at value
      omega
    · omega
  exact actual_h_center_previous (L-1) k
    (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
    (columnSum g (L-1)) (columnSum f (L-1)) (columnSum e L) (columnSum d L)
    admissible noOverflow map positive center

/-- The original seven caller inputs are literal. The required earlier
time bound is derived from the existing first-palindrome clock theorem. -/
theorem actual_first_hit_h_previous
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    ((((((((((((AZeroFollowerElevenExclusion.ZeroFollowerFrontier t L d ∧
      (∀ (m : Nat) (e f : Nat → Nat), L = 2*m+13 →
        Canonical (orbit 196 (t-1)) e L →
        Canonical (orbit 196 (t-2)) f (L-1) →
        carry (columnSum e L) L = 0 →
        carry (columnSum f (L-1)) (L-1) = 1 →
        wordPrefix (columnSum e L) (m+5) = ZeroGapA.source m 10 →
        wordPrefix (columnSum f (L-1)) (m+5) =
          ZeroGapASecond.join [14,14,0] m 0 [14,14] →
        AZeroThirteenSameHistory.ThirteenBoundaryData t m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat), 2*m+13≤L →
      Canonical (orbit 196 (t-1)) e L →
      Canonical (orbit 196 (t-2)) f (L-1) →
      carry (columnSum e L) L=0 →
      carry (columnSum f (L-1)) (L-1)=1 →
      wordPrefix (columnSum e L) (m+5)=ZeroGapA.source m 10 →
      wordPrefix (columnSum f (L-1)) (m+5)=
        ZeroGapASecond.join [14,14,0] m 0 [14,14] →
      ActualResetSuffixData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      ActualResetSuffixData t L m d e f → ResolvedResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      ResolvedResetData t L m d e f → HighCenterResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      HighCenterResetData t L m d e f → CompletedLowNineData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      CompletedLowNineData t L m d e f → HighSevenResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      HighSevenResetData t L m d e f → HighZeroResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      HighZeroResetData t L m d e f → TwelveResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      TwelveResetData t L m d e f → OneResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      OneResetData t L m d e f → FirstHitOneResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      FirstHitOneResetData t L m d e f → FirstHighResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      FirstHighResetData t L m d e f → FirstHighPostResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      FirstHighPostResetData t L m d e f → FirstHighHPreviousData t L m d e f) := by
  have old := actual_first_hit_post_high t L d hcan hc hfirst hpal
  have late := Direct196Overflow.FirstHitClock105.palindrome_successor_late t hpal
  refine ⟨old,?_⟩
  intro m e f given
  exact actual_supplied_h_previous_data t L m d e f (by omega) given

end Direct196Overflow.AZeroFirstHighHPredecessor
