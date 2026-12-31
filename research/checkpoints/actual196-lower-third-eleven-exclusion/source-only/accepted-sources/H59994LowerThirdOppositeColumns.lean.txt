import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196TwoFourteenOuterDescent
import P196.Actual196TwoFourteenOuterOneZeroNineSixteenRestriction
import P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
import P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection

/-! SOURCE_ONLY_UNCOMPILED. Actual lower-third refinement from eight saved
five-prefix rows and the existing CP157 actual [2,9,0,11] exclusion.
No new inverse equation is evaluated. The private previous_five glue is
reused literally from Root's lower-five source; the accepted predecessor
factory and CP157 theorem are imported, never reproved.
All original supplied witnesses and both source modes are retained until
the accepted lower-sixth selection determines the growing case. -/
namespace P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994ExplorationCheckpoint
open P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def closedParents : List (List Nat) := [[4,18,1,3,11],[4,18,1,3,15],[4,18,5,18,0],[4,18,5,18,5]]

def closedRows : List (List Nat) := [[9,16,3,7,2],[9,16,3,7,11],[9,16,12,16,2],[9,16,12,16,11]]

private theorem saved_predecessors
    (target : List Nat) (sources : List (List Nat))
    (listed : (target,sources)∈newExploredRows) :
    prefixPredecessors target=sources := by
  have checked := (List.all_eq_true.mp complete_new_explored_rows) (target,sources) listed
  change decide (prefixPredecessors target=sources)=true at checked
  exact of_decide_eq_true checked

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

theorem actual_closed_parent_impossible
    (t W : Nat) (d : Nat → Nat) (wide : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5∈closedParents) : False := by
  obtain ⟨e,K,history,upper,sourceRoom,member⟩ := previous_five t W d wide can
  simp only [closedParents,List.mem_cons,List.not_mem_nil,or_false] at word
  rcases word with word | word | word | word
  · rw [word,saved_predecessors [4,18,1,3,11] [[2,9,0,11,15]] (by decide)] at member
    have previousWord := List.mem_singleton.mp member
    have previousHead := congrArg (fun xs : List Nat => xs.take 4) previousWord
    change wordPrefix (columnSum e K) 4=[2,9,0,11] at previousHead
    exact Actual196TwoFourteenOuterOneZero.actual_two_nine_zero_eleven_impossible
      (t-1) K e sourceRoom history.1 previousHead
  · rw [word,saved_predecessors [4,18,1,3,15] [[2,9,0,11,17]] (by decide)] at member
    have previousWord := List.mem_singleton.mp member
    have previousHead := congrArg (fun xs : List Nat => xs.take 4) previousWord
    change wordPrefix (columnSum e K) 4=[2,9,0,11] at previousHead
    exact Actual196TwoFourteenOuterOneZero.actual_two_nine_zero_eleven_impossible
      (t-1) K e sourceRoom history.1 previousHead
  · rw [word,saved_predecessors [4,18,5,18,0] [] (by decide)] at member
    simp at member
  · rw [word,saved_predecessors [4,18,5,18,5] [] (by decide)] at member
    simp at member

#print axioms actual_closed_parent_impossible

private theorem closed_rows_predecessors
    (target source : List Nat) (listed : target∈closedRows)
    (member : source∈prefixPredecessors target) : source∈closedParents := by
  simp only [closedRows,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · rw [saved_predecessors [9,16,3,7,2] [[4,18,1,3,11]] (by decide)] at member
    have word := List.mem_singleton.mp member
    rw [word]
    decide
  · rw [saved_predecessors [9,16,3,7,11] [[4,18,1,3,15]] (by decide)] at member
    have word := List.mem_singleton.mp member
    rw [word]
    decide
  · rw [saved_predecessors [9,16,12,16,2] [[4,18,5,18,0]] (by decide)] at member
    have word := List.mem_singleton.mp member
    rw [word]
    decide
  · rw [saved_predecessors [9,16,12,16,11] [[4,18,5,18,5]] (by decide)] at member
    have word := List.mem_singleton.mp member
    rw [word]
    decide

theorem actual_equal_bits_impossible
    (t W : Nat) (d : Nat → Nat) (wide : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5∈closedRows) : False := by
  obtain ⟨e,K,history,upper,sourceRoom,member⟩ := previous_five t W d (by omega) can
  have selected := closed_rows_predecessors
    (wordPrefix (columnSum d W) 5) (wordPrefix (columnSum e K) 5) word member
  exact actual_closed_parent_impossible (t-1) K e (by omega) history.1 selected

#print axioms actual_equal_bits_impossible

private theorem growing_rows_facts
    (Y : Nat) (s : List Nat) (lo : 2≤Y) (hi : Y≤3)
    (member : s∈lowerThirdGrowingRows Y) :
    s.getD 1 0=16 ∧ (s.getD 2 0=3 ∨ s.getD 2 0=12) ∧
      (s.getD 3 0=7 ∨ s.getD 3 0=16) ∧
      (s.getD 4 0=2 ∨ s.getD 4 0=11) ∧
      (s.getD 5 0=9 ∨ s.getD 5 0=18) := by
  have checked : ∀ y : Fin 2,
      (lowerThirdGrowingRows (y.val+2)).all (fun row =>
        decide (row.getD 1 0=16 ∧ (row.getD 2 0=3 ∨ row.getD 2 0=12) ∧
          (row.getD 3 0=7 ∨ row.getD 3 0=16) ∧
          (row.getD 4 0=2 ∨ row.getD 4 0=11) ∧
          (row.getD 5 0=9 ∨ row.getD 5 0=18)))=true := by decide
  have choices : Y=2 ∨ Y=3 := by omega
  rcases choices with rfl | rfl
  · exact of_decide_eq_true ((List.all_eq_true.mp (checked ⟨0,by decide⟩)) s member)
  · exact of_decide_eq_true ((List.all_eq_true.mp (checked ⟨1,by decide⟩)) s member)

private theorem source_width
    (q : Nat → Nat) (K Y : Nat) (room : 6≤K)
    (ad : Admissible K q) (lo : 2≤Y) (hi : Y≤3)
    (word : wordPrefix q 6∈lowerThirdGrowingRows Y) : 11≤K := by
  have facts := growing_rows_facts Y (wordPrefix q 6) lo hi word
  change q 1=16 ∧ (q 2=3 ∨ q 2=12) ∧ (q 3=7 ∨ q 3=16) ∧
    (q 4=2 ∨ q 4=11) ∧ (q 5=9 ∨ q 5=18) at facts
  obtain ⟨h1,h2,h3,h4,h5⟩ := facts
  have not6 : K≠6 := by
    intro hK
    have reflected := ad.2.2.2.1 1 (by omega)
    have equal : q 1=q 4 := by simpa only [hK] using reflected
    rcases h4 with h4 | h4 <;> omega
  have not7 : K≠7 := by
    intro hK
    have reflected := ad.2.2.2.1 1 (by omega)
    have equal : q 1=q 5 := by simpa only [hK] using reflected
    rcases h5 with h5 | h5 <;> omega
  have not8 : K≠8 := by
    intro hK
    have reflected := ad.2.2.2.1 2 (by omega)
    have equal : q 2=q 5 := by simpa only [hK] using reflected
    rcases h2 with h2 | h2 <;> rcases h5 with h5 | h5 <;> omega
  have not9 : K≠9 := by
    intro hK
    have reflected := ad.2.2.2.1 3 (by omega)
    have equal : q 3=q 5 := by simpa only [hK] using reflected
    rcases h3 with h3 | h3 <;> rcases h5 with h5 | h5 <;> omega
  have not10 : K≠10 := by
    intro hK
    have reflected := ad.2.2.2.1 4 (by omega)
    have equal : q 4=q 5 := by simpa only [hK] using reflected
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> omega
  omega

private theorem growing_rows_opposite
    (Y : Nat) (s : List Nat) (lo : 2≤Y) (hi : Y≤3)
    (member : s∈lowerThirdGrowingRows Y) :
    s.take 5∈closedRows ∨ s.getD 2 0+s.getD 3 0=19 := by
  have checked : ∀ y : Fin 2,
      (lowerThirdGrowingRows (y.val+2)).all (fun row =>
        decide (row.take 5∈closedRows ∨ row.getD 2 0+row.getD 3 0=19))=true := by decide
  have choices : Y=2 ∨ Y=3 := by omega
  rcases choices with rfl | rfl
  · exact of_decide_eq_true ((List.all_eq_true.mp (checked ⟨0,by decide⟩)) s member)
  · exact of_decide_eq_true ((List.all_eq_true.mp (checked ⟨1,by decide⟩)) s member)

theorem supplied_lower_third_opposite_columns
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[10,6,10,10,9,Y+9]) :
    (PreviousColumnRow t W d e K mode ∧ Y≤3 ∧
      wordPrefix (columnSum e K) 6∈lowerThirdGrowingRows Y ∧
      mode=1 ∧ K+1=W) ∧
    11≤K ∧ 12≤W ∧ columnSum e K 2+columnSum e K 3=19 := by
  have retained := supplied_lower_third_sixth
    t W d e K mode Y history sourceRoom targetRoom lo hi word
  have ad := canonical_admissible _ _ _ history.1
  have wide := source_width (columnSum e K) K Y sourceRoom ad lo retained.2.1 retained.2.2.1
  have alternatives := growing_rows_opposite Y (wordPrefix (columnSum e K) 6)
    lo retained.2.1 retained.2.2.1
  have opposite : columnSum e K 2+columnSum e K 3=19 := by
    rcases alternatives with excluded | good
    · change wordPrefix (columnSum e K) 5∈closedRows at excluded
      exact False.elim (actual_equal_bits_impossible (t-1) K e (by omega) history.1 excluded)
    · exact good
  exact ⟨retained,wide,by omega,opposite⟩

#print axioms supplied_lower_third_opposite_columns

end P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns
