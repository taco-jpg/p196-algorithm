import P196.Agent124ForwardInvariant.A124W3Tree
import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196TwoFourteenOuterDescent

/-! SOURCE_ONLY_UNCOMPILED. Three new sixth-prefix inverse rows after
[1,7,7,2,1,Y], Y in[2,4]. Retain the complete supplied actual transition;
all twenty rows remain, and physical overflow/width follow on that witness. -/
namespace P196.Actual196NongrowthAdjacency.H59994SecondEarlierSixthRows
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def secondEarlierRows (Y : Nat) : List (List Nat) :=
  [[10,6,1,1,0,Y],
   [10,6,1,1,0,Y+9],
   [10,6,1,10,0,Y],
   [10,6,1,10,0,Y+9],
   [10,6,1,10,9,Y+9],
   [10,6,10,1,0,Y],
   [10,6,10,1,0,Y+9],
   [10,6,10,10,0,Y],
   [10,6,10,10,0,Y+9],
   [10,6,10,10,9,Y+9],
   [10,15,1,1,0,Y],
   [10,15,1,1,0,Y+9],
   [10,15,1,10,0,Y],
   [10,15,1,10,0,Y+9],
   [10,15,1,10,9,Y+9],
   [10,15,10,1,0,Y],
   [10,15,10,1,0,Y+9],
   [10,15,10,10,0,Y],
   [10,15,10,10,0,Y+9],
   [10,15,10,10,9,Y+9]]

theorem selected_second_earlier_predecessors
    (Y : Nat) (lo : 2≤Y) (hi : Y≤4) :
    prefixPredecessors [1,7,7,2,1,Y] = secondEarlierRows Y := by
  have hy : Y=2 ∨ Y=3 ∨ Y=4 := by omega
  rcases hy with rfl | rfl | rfl
  all_goals decide

theorem supplied_second_earlier_sixth
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[1,7,7,2,1,Y]) :
    PreviousColumnRow t W d e K mode ∧
    wordPrefix (columnSum e K) 6∈secondEarlierRows Y ∧ mode=1 ∧ K+1=W := by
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
  rw [image,word,selected_second_earlier_predecessors Y lo hi] at member
  have heads : ∀ s∈secondEarlierRows Y, s.getD 0 0=10 := by
    simp [secondEarlierRows]
  have head := heads (wordPrefix (columnSum e K) 6) member
  change columnSum e K 0=10 at head
  have inner := DecimalDigits.carry_bounded (columnSum e K) K
    ad.2.2.1 (K-1) (by omega)
  have reverse := (folded_carry_transition (columnSum e K) K 0
    (by omega) ad.2.2.2.1).2
  change DecimalDigits.carry (columnSum e K) K=
    (columnSum e K 0+DecimalDigits.carry (columnSum e K) (K-1))/10 at reverse
  rw [head] at reverse
  have one : DecimalDigits.carry (columnSum e K) K=1 := by omega
  have suppliedMode := history.2.2.2
  have modeOne : mode=1 := by omega
  have width := history.2.1
  change (if DecimalDigits.carry (columnSum e K) K=0 then K else K+1)=W at width
  rw [one] at width
  change K+1=W at width
  exact ⟨history,member,modeOne,width⟩

#print axioms selected_second_earlier_predecessors
#print axioms supplied_second_earlier_sixth

theorem remaining_growing_heads_invariant :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [10,6,1])=some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [10,6,10])=some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [10,15,1])=some 0 := by
  decide

#print axioms remaining_growing_heads_invariant
end P196.Actual196NongrowthAdjacency.H59994SecondEarlierSixthRows
