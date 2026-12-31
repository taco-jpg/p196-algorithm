import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196TwoFourteenOuterDescent
import P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions

/-! SOURCE_ONLY_UNCOMPILED. Twelve new sixth-column inverse rows in the
reserved lower H families. The actual third family retains the SAME supplied
transition and must grow; Y=4 is excluded by accepted Native28. -/
namespace P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def lowerThirdGrowingRows (Y : Nat) : List (List Nat) :=
  if Y=2 then [[9,16,3,7,2,9],[9,16,3,7,2,18],[9,16,3,7,11,18],[9,16,3,16,2,9],[9,16,3,16,2,18],[9,16,3,16,11,18],[9,16,12,7,2,9],[9,16,12,7,2,18],[9,16,12,7,11,18],[9,16,12,16,2,9],[9,16,12,16,2,18],[9,16,12,16,11,18]]
  else if Y=3 then [[9,16,3,7,2,9],[9,16,3,16,2,9],[9,16,12,7,2,9],[9,16,12,16,2,9]]
  else []

theorem lower_first_predecessors
    (Y n : Nat) (lo : 2≤Y) (hi : Y≤4) (hn : n<2) :
    prefixPredecessors [10,6,1,1,0,Y+9*n] =
      [[5,3,0,10,9,9+(Y+9*n+1)/2]] := by
  have hy : Y=2 ∨ Y=3 ∨ Y=4 := by omega
  have hn' : n=0 ∨ n=1 := by omega
  rcases hy with rfl | rfl | rfl <;> rcases hn' with rfl | rfl
  all_goals decide

#print axioms lower_first_predecessors

theorem lower_second_predecessors
    (Y : Nat) (lo : 2≤Y) (hi : Y≤4) :
    prefixPredecessors [10,6,1,10,9,Y+9] =
      [[5,3,0,15,4,(Y+9)/2],[5,3,0,15,9,(Y+8)/2]] := by
  have hy : Y=2 ∨ Y=3 ∨ Y=4 := by omega
  rcases hy with rfl | rfl | rfl
  all_goals decide

#print axioms lower_second_predecessors

theorem lower_third_predecessors
    (Y : Nat) (lo : 2≤Y) (hi : Y≤4) :
    prefixPredecessors [10,6,10,10,9,Y+9] =
      [5,3,5,5,4,10+(Y+9)/2] :: lowerThirdGrowingRows Y := by
  have hy : Y=2 ∨ Y=3 ∨ Y=4 := by omega
  rcases hy with rfl | rfl | rfl
  all_goals decide

#print axioms lower_third_predecessors

theorem supplied_lower_third_sixth
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[10,6,10,10,9,Y+9]) :
    PreviousColumnRow t W d e K mode ∧ Y≤3 ∧
      wordPrefix (columnSum e K) 6∈lowerThirdGrowingRows Y ∧
      mode=1 ∧ K+1=W := by
  have ad := canonical_admissible _ _ _ history.1
  have member := actual_mem_prefixPredecessors
    (columnSum e K) K 6 ad (by decide) sourceRoom
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=
      wordPrefix (columnSum d W) 6 := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=
      [columnSum d W 0,columnSum d W 1,columnSum d W 2,
       columnSum d W 3,columnSum d W 4,columnSum d W 5]
    rw [history.2.2.1 0 (by omega),history.2.2.1 1 (by omega),
      history.2.2.1 2 (by omega),history.2.2.1 3 (by omega),
      history.2.2.1 4 (by omega),history.2.2.1 5 (by omega)]
  rw [image,word,lower_third_predecessors Y lo hi] at member
  have growing : wordPrefix (columnSum e K) 6∈lowerThirdGrowingRows Y := by
    rcases List.mem_cons.mp member with bad | good
    · have head := congrArg (fun xs : List Nat => xs.take 3) bad
      change wordPrefix (columnSum e K) 3=[5,3,5] at head
      exact False.elim
        (P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions.actual_five_three_five_impossible
          (t-1) K e history.1 head)
    · exact good
  have small : Y≤3 := by
    apply Classical.byContradiction
    intro hn
    have hy : Y=4 := by omega
    simp [lowerThirdGrowingRows,hy] at growing
  have heads : ∀ s∈lowerThirdGrowingRows Y, s.getD 0 0=9 := by
    by_cases h2 : Y=2
    · simp [lowerThirdGrowingRows,h2]
    · by_cases h3 : Y=3 <;> simp [lowerThirdGrowingRows,h2,h3]
  have sourceHead := heads (wordPrefix (columnSum e K) 6) growing
  change columnSum e K 0=9 at sourceHead
  have targetHead := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change columnSum d W 0=10 at targetHead
  have emitted := history.2.2.1 0 (by omega)
  have bounded := DecimalDigits.carry_bounded (columnSum e K) K
    ad.2.2.1 K (Nat.le_refl K)
  have inner := DecimalDigits.carry_bounded (columnSum e K) K
    ad.2.2.1 (K-1) (by omega)
  have overflow : DecimalDigits.carry (columnSum e K) K=1 := by
    apply Classical.byContradiction
    intro hn
    have zero : DecimalDigits.carry (columnSum e K) K=0 := by omega
    have emission := folded_emission_no_overflow (columnSum e K) K 0
      (by omega) ad.2.2.2.1 zero
    simp only [sourceHead,DecimalDigits.carry,Nat.add_zero,Nat.sub_zero] at emission
    omega
  have suppliedMode := history.2.2.2
  have modeOne : mode=1 := by omega
  have width := history.2.1
  change (if DecimalDigits.carry (columnSum e K) K=0 then K else K+1)=W at width
  rw [overflow] at width
  change K+1=W at width
  exact ⟨history,small,growing,modeOne,width⟩

#print axioms supplied_lower_third_sixth

theorem actual_lower_third_thirteen_impossible
    (t W : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,6,10,10,9,13]) : False := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,canE,width,columns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  have widthBound : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have sourceRoom : 6≤K := by omega
  have history : PreviousColumnRow t W d e K
      (DecimalDigits.carry (columnSum e K) K) :=
    ⟨canE,width,columns,rfl⟩
  have result := supplied_lower_third_sixth t W d e K
    (DecimalDigits.carry (columnSum e K) K) 4 history sourceRoom
    (by omega) (by decide) (by decide) word
  have small := result.2.1
  omega

#print axioms actual_lower_third_thirteen_impossible

end P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection
