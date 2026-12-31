import P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
import P196.Actual196NongrowthAdjacency.H59994SecondEarlierSixthRows
import P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions

/-! SOURCE_ONLY_UNCOMPILED. Formalize four already saved closed five-prefixes
using the complete stored inverse certificate and accepted Native28 exclusions.
Filter the SAME twenty-row sixth selection to seven; no inverse is regenerated. -/
namespace P196.Actual196NongrowthAdjacency.H59994SecondEarlierFiltered
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
open P196.Actual196NongrowthAdjacency.H59994SecondEarlierSixthRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def closedIncomingFives : List (List Nat) :=
  [[10,6,1,10,0],[10,6,10,1,0],[10,6,10,10,0],[10,15,1,1,0]]

def filteredEarlierRows (Y : Nat) : List (List Nat) :=
  [[10,6,1,1,0,Y],
   [10,6,1,1,0,Y+9],
   [10,6,1,10,9,Y+9],
   [10,6,10,10,9,Y+9],
   [10,15,1,10,0,Y],
   [10,15,1,10,0,Y+9],
   [10,15,1,10,9,Y+9]]

private theorem checked_saved_row
    (target : List Nat) (sources : List (List Nat))
    (listed : (target,sources)∈newExploredRows) :
    prefixPredecessors target=sources := by
  have checked := (List.all_eq_true.mp complete_new_explored_rows)
    (target,sources) listed
  change decide (prefixPredecessors target=sources)=true at checked
  exact of_decide_eq_true checked

private theorem closed_predecessor_head
    (target source : List Nat) (bad : target∈closedIncomingFives)
    (member : source∈prefixPredecessors target) :
    source.take 3=[5,3,5] := by
  simp only [closedIncomingFives,List.mem_cons,List.mem_singleton] at bad
  rcases bad with rfl | rfl | rfl | rfl
  · rw [checked_saved_row [10,6,1,10,0] [] (by decide)] at member
    simp at member
  · rw [checked_saved_row [10,6,10,1,0] [[5,3,5,0,10]] (by decide)] at member
    have same : source=[5,3,5,0,10] := by simpa only [List.mem_singleton] using member
    rw [same]
  · rw [checked_saved_row [10,6,10,10,0] [[5,3,5,5,0]] (by decide)] at member
    have same : source=[5,3,5,5,0] := by simpa only [List.mem_singleton] using member
    rw [same]
  · rw [checked_saved_row [10,15,1,1,0] [] (by decide)] at member
    simp at member

theorem actual_closed_five_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5∈closedIncomingFives) : False := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,canE,width,columns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  have widthBound : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have sourceRoom : 5≤K := by omega
  have ad := canonical_admissible _ _ _ canE
  have member := actual_mem_prefixPredecessors
    (columnSum e K) K 5 ad (by decide) sourceRoom
  have image : wordPrefix (nextColumns (columnSum e K) K) 5=
      wordPrefix (columnSum d W) 5 := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4]=
      [columnSum d W 0,columnSum d W 1,columnSum d W 2,
       columnSum d W 3,columnSum d W 4]
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega),columns 4 (by omega)]
  rw [image] at member
  have head := closed_predecessor_head
    (wordPrefix (columnSum d W) 5) (wordPrefix (columnSum e K) 5) word member
  change wordPrefix (columnSum e K) 3=[5,3,5] at head
  exact P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions.actual_five_three_five_impossible
    (t-1) K e canE head

theorem supplied_second_earlier_filtered
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[1,7,7,2,1,Y]) :
    (PreviousColumnRow t W d e K mode ∧
      wordPrefix (columnSum e K) 6∈secondEarlierRows Y ∧ mode=1 ∧ K+1=W) ∧
    wordPrefix (columnSum e K) 6∈filteredEarlierRows Y := by
  have keep := supplied_second_earlier_sixth t W d e K mode Y
    history sourceRoom targetRoom lo hi word
  have candidates := keep.2.1
  simp only [secondEarlierRows,List.mem_cons,List.mem_singleton] at candidates
  rcases candidates with row0 | row1 | row2 | row3 | row4 | row5 | row6 | row7 | row8 | row9 | row10 | row11 | row12 | row13 | row14 | row15 | row16 | row17 | row18 | row19
  · refine ⟨keep,?_⟩
    simp [filteredEarlierRows,row0]
  · refine ⟨keep,?_⟩
    simp [filteredEarlierRows,row1]
  · have prefEq := congrArg (fun xs : List Nat => xs.take 5) row2
    change wordPrefix (columnSum e K) 5=[10,6,1,10,0] at prefEq
    have bad : wordPrefix (columnSum e K) 5∈closedIncomingFives := by
      simp [closedIncomingFives,prefEq]
    exact False.elim (actual_closed_five_impossible (t-1) K e sourceRoom history.1 bad)
  · have prefEq := congrArg (fun xs : List Nat => xs.take 5) row3
    change wordPrefix (columnSum e K) 5=[10,6,1,10,0] at prefEq
    have bad : wordPrefix (columnSum e K) 5∈closedIncomingFives := by
      simp [closedIncomingFives,prefEq]
    exact False.elim (actual_closed_five_impossible (t-1) K e sourceRoom history.1 bad)
  · refine ⟨keep,?_⟩
    simp [filteredEarlierRows,row4]
  · have prefEq := congrArg (fun xs : List Nat => xs.take 5) row5
    change wordPrefix (columnSum e K) 5=[10,6,10,1,0] at prefEq
    have bad : wordPrefix (columnSum e K) 5∈closedIncomingFives := by
      simp [closedIncomingFives,prefEq]
    exact False.elim (actual_closed_five_impossible (t-1) K e sourceRoom history.1 bad)
  · have prefEq := congrArg (fun xs : List Nat => xs.take 5) row6
    change wordPrefix (columnSum e K) 5=[10,6,10,1,0] at prefEq
    have bad : wordPrefix (columnSum e K) 5∈closedIncomingFives := by
      simp [closedIncomingFives,prefEq]
    exact False.elim (actual_closed_five_impossible (t-1) K e sourceRoom history.1 bad)
  · have prefEq := congrArg (fun xs : List Nat => xs.take 5) row7
    change wordPrefix (columnSum e K) 5=[10,6,10,10,0] at prefEq
    have bad : wordPrefix (columnSum e K) 5∈closedIncomingFives := by
      simp [closedIncomingFives,prefEq]
    exact False.elim (actual_closed_five_impossible (t-1) K e sourceRoom history.1 bad)
  · have prefEq := congrArg (fun xs : List Nat => xs.take 5) row8
    change wordPrefix (columnSum e K) 5=[10,6,10,10,0] at prefEq
    have bad : wordPrefix (columnSum e K) 5∈closedIncomingFives := by
      simp [closedIncomingFives,prefEq]
    exact False.elim (actual_closed_five_impossible (t-1) K e sourceRoom history.1 bad)
  · refine ⟨keep,?_⟩
    simp [filteredEarlierRows,row9]
  · have prefEq := congrArg (fun xs : List Nat => xs.take 5) row10
    change wordPrefix (columnSum e K) 5=[10,15,1,1,0] at prefEq
    have bad : wordPrefix (columnSum e K) 5∈closedIncomingFives := by
      simp [closedIncomingFives,prefEq]
    exact False.elim (actual_closed_five_impossible (t-1) K e sourceRoom history.1 bad)
  · have prefEq := congrArg (fun xs : List Nat => xs.take 5) row11
    change wordPrefix (columnSum e K) 5=[10,15,1,1,0] at prefEq
    have bad : wordPrefix (columnSum e K) 5∈closedIncomingFives := by
      simp [closedIncomingFives,prefEq]
    exact False.elim (actual_closed_five_impossible (t-1) K e sourceRoom history.1 bad)
  · refine ⟨keep,?_⟩
    simp [filteredEarlierRows,row12]
  · refine ⟨keep,?_⟩
    simp [filteredEarlierRows,row13]
  · refine ⟨keep,?_⟩
    simp [filteredEarlierRows,row14]
  · have head := congrArg (fun xs : List Nat => xs.take 3) row15
    change wordPrefix (columnSum e K) 3=[10,15,10] at head
    exact False.elim
      (P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions.actual_ten_fifteen_ten_impossible
        (t-1) K e history.1 head)
  · have head := congrArg (fun xs : List Nat => xs.take 3) row16
    change wordPrefix (columnSum e K) 3=[10,15,10] at head
    exact False.elim
      (P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions.actual_ten_fifteen_ten_impossible
        (t-1) K e history.1 head)
  · have head := congrArg (fun xs : List Nat => xs.take 3) row17
    change wordPrefix (columnSum e K) 3=[10,15,10] at head
    exact False.elim
      (P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions.actual_ten_fifteen_ten_impossible
        (t-1) K e history.1 head)
  · have head := congrArg (fun xs : List Nat => xs.take 3) row18
    change wordPrefix (columnSum e K) 3=[10,15,10] at head
    exact False.elim
      (P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions.actual_ten_fifteen_ten_impossible
        (t-1) K e history.1 head)
  · have head := congrArg (fun xs : List Nat => xs.take 3) row19
    change wordPrefix (columnSum e K) 3=[10,15,10] at head
    exact False.elim
      (P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions.actual_ten_fifteen_ten_impossible
        (t-1) K e history.1 head)

#print axioms actual_closed_five_impossible
#print axioms supplied_second_earlier_filtered
end P196.Actual196NongrowthAdjacency.H59994SecondEarlierFiltered
