import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196TwoFourteenOuterDescent
import P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint

/-! SOURCE_ONLY_UNCOMPILED. Four new empty four-prefix inverse rows close
nine previously saved five-prefix rows by three actual predecessor steps.
The current original widths are respectively at least5/6/7/8.
No old inverse row or accepted proof is regenerated. -/
namespace P196.Actual196NongrowthAdjacency.H59994LowerFiveExclusions
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def closedLowerFours : List (List Nat) := [[1,5,9,17],[1,5,14,16],[1,5,9,18],[1,5,14,18]]

def closedLowerLevel0 : List (List Nat) := [[2,11,9,14,14],[2,11,9,17,1],[2,11,9,17,4],[2,11,9,17,9]]

def closedLowerLevel1 : List (List Nat) := [[5,3,0,10,9],[5,3,0,15,4],[5,3,0,15,9]]

def closedLowerLevel2 : List (List Nat) := [[10,6,1,1,0],[10,6,1,10,9]]

private theorem saved_predecessors
    (target : List Nat) (sources : List (List Nat))
    (listed : (target,sources)∈newExploredRows) :
    prefixPredecessors target=sources := by
  have checked := (List.all_eq_true.mp complete_new_explored_rows) (target,sources) listed
  change decide (prefixPredecessors target=sources)=true at checked
  exact of_decide_eq_true checked

private theorem predecessor_level0
    (target source : List Nat) (listed : target∈closedLowerLevel0)
    (member : source∈prefixPredecessors target) : source.take 4∈closedLowerFours := by
  simp only [closedLowerLevel0,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · rw [saved_predecessors [2,11,9,14,14] [[1,5,9,17,6],[1,5,14,16,16]] (by decide)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    all_goals decide
  · rw [saved_predecessors [2,11,9,17,1] [[1,5,9,18,10],[1,5,14,18,0]] (by decide)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    all_goals decide
  · rw [saved_predecessors [2,11,9,17,4] [[1,5,9,18,11],[1,5,14,18,1]] (by decide)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    all_goals decide
  · rw [saved_predecessors [2,11,9,17,9] [[1,5,9,18,14],[1,5,14,18,4],[1,5,14,18,9]] (by decide)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    all_goals decide

private theorem predecessor_level1
    (target source : List Nat) (listed : target∈closedLowerLevel1)
    (member : source∈prefixPredecessors target) : source∈closedLowerLevel0 := by
  simp only [closedLowerLevel1,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl
  · rw [saved_predecessors [5,3,0,10,9] [[2,11,9,14,14]] (by decide)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl
    all_goals decide
  · rw [saved_predecessors [5,3,0,15,4] [[2,11,9,17,1]] (by decide)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl
    all_goals decide
  · rw [saved_predecessors [5,3,0,15,9] [[2,11,9,17,4],[2,11,9,17,9]] (by decide)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    all_goals decide

private theorem predecessor_level2
    (target source : List Nat) (listed : target∈closedLowerLevel2)
    (member : source∈prefixPredecessors target) : source∈closedLowerLevel1 := by
  simp only [closedLowerLevel2,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl
  · rw [saved_predecessors [10,6,1,1,0] [[5,3,0,10,9]] (by decide)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl
    all_goals decide
  · rw [saved_predecessors [10,6,1,10,9] [[5,3,0,15,4],[5,3,0,15,9]] (by decide)] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    all_goals decide

private theorem previous_five
    (t W : Nat) (d : Nat → Nat) (wide : 6≤W)
    (can : Canonical (orbit 196 t) d W) :
    ∃ e K, PreviousColumnRow t W d e K
      (DecimalDigits.carry (columnSum e K) K) ∧ W≤K+1 ∧ 5≤K ∧
      wordPrefix (columnSum e K) 5∈prefixPredecessors (wordPrefix (columnSum d W) 5) := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,canE,width,columns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  have widthBound : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have upper : W≤K+1 := by omega
  have sourceRoom : 5≤K := by omega
  have history : PreviousColumnRow t W d e K
      (DecimalDigits.carry (columnSum e K) K) :=
    ⟨canE,width,columns,rfl⟩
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
  exact ⟨e,K,history,upper,sourceRoom,member⟩

theorem closed_four_predecessors
    (target : List Nat) (listed : target∈closedLowerFours) :
    prefixPredecessors target=[] := by
  simp only [closedLowerFours,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  all_goals decide

#print axioms closed_four_predecessors

theorem actual_closed_lower_four_impossible
    (t W : Nat) (d : Nat → Nat) (wide : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4∈closedLowerFours) : False := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,canE,width,columns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  have widthBound : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have sourceRoom : 4≤K := by omega
  have ad := canonical_admissible _ _ _ canE
  have member := actual_mem_prefixPredecessors
    (columnSum e K) K 4 ad (by decide) sourceRoom
  have image : wordPrefix (nextColumns (columnSum e K) K) 4=
      wordPrefix (columnSum d W) 4 := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3]=
      [columnSum d W 0,columnSum d W 1,columnSum d W 2,columnSum d W 3]
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega)]
  rw [image,closed_four_predecessors _ word] at member
  simp at member

#print axioms actual_closed_lower_four_impossible

theorem actual_closed_lower_level0_impossible
    (t W : Nat) (d : Nat → Nat) (wide : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5∈closedLowerLevel0) : False := by
  obtain ⟨e,K,history,upper,sourceRoom,member⟩ :=
    previous_five t W d (by omega) can
  have selected := predecessor_level0
    (wordPrefix (columnSum d W) 5) (wordPrefix (columnSum e K) 5) word member
  change wordPrefix (columnSum e K) 4∈closedLowerFours at selected
  exact actual_closed_lower_four_impossible (t-1) K e sourceRoom history.1 selected

#print axioms actual_closed_lower_level0_impossible

theorem actual_closed_lower_level1_impossible
    (t W : Nat) (d : Nat → Nat) (wide : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5∈closedLowerLevel1) : False := by
  obtain ⟨e,K,history,upper,sourceRoom,member⟩ :=
    previous_five t W d (by omega) can
  have selected := predecessor_level1
    (wordPrefix (columnSum d W) 5) (wordPrefix (columnSum e K) 5) word member
  exact actual_closed_lower_level0_impossible (t-1) K e (by omega) history.1 selected

#print axioms actual_closed_lower_level1_impossible

theorem actual_closed_lower_level2_impossible
    (t W : Nat) (d : Nat → Nat) (wide : 8≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5∈closedLowerLevel2) : False := by
  obtain ⟨e,K,history,upper,sourceRoom,member⟩ :=
    previous_five t W d (by omega) can
  have selected := predecessor_level2
    (wordPrefix (columnSum d W) 5) (wordPrefix (columnSum e K) 5) word member
  exact actual_closed_lower_level1_impossible (t-1) K e (by omega) history.1 selected

#print axioms actual_closed_lower_level2_impossible

end P196.Actual196NongrowthAdjacency.H59994LowerFiveExclusions
