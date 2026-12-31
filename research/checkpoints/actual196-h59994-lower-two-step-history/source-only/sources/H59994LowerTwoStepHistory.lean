import P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection

/-! SOURCE_ONLY_UNCOMPILED. Eight new second-step six-column rows,
with an actual two-nongrowth history for the first lower H family.
All old inverse rows and Native28 are imported, not regenerated. -/
namespace P196.Actual196NongrowthAdjacency.H59994LowerTwoStepHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem actual_previous_six
    (t W : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W) :
    ∃ e K mode, PreviousColumnRow t W d e K mode ∧ 6≤K ∧
      wordPrefix (columnSum e K) 6∈prefixPredecessors (wordPrefix (columnSum d W) 6) := by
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
  have ad := canonical_admissible _ _ _ canE
  have member := actual_mem_prefixPredecessors
    (columnSum e K) K 6 ad (by decide) sourceRoom
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=
      wordPrefix (columnSum d W) 6 := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=
      [columnSum d W 0,columnSum d W 1,columnSum d W 2,
       columnSum d W 3,columnSum d W 4,columnSum d W 5]
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]
  rw [image] at member
  exact ⟨e,K,DecimalDigits.carry (columnSum e K) K,history,sourceRoom,member⟩

private theorem supplied_small_head_nongrowing
    (t W : Nat) (d e : Nat → Nat) (K mode : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (room : 6≤K) (small : columnSum e K 0≤8) : mode=0 ∧ K=W := by
  have ad := canonical_admissible _ _ _ history.1
  have inner := DecimalDigits.carry_bounded (columnSum e K) K
    ad.2.2.1 (K-1) (by omega)
  have reverse := (folded_carry_transition (columnSum e K) K 0
    (by omega) ad.2.2.2.1).2
  change DecimalDigits.carry (columnSum e K) K=
    (columnSum e K 0+DecimalDigits.carry (columnSum e K) (K-1))/10 at reverse
  have zero : DecimalDigits.carry (columnSum e K) K=0 := by omega
  have suppliedMode := history.2.2.2
  have modeZero : mode=0 := by omega
  have width := history.2.1
  change (if DecimalDigits.carry (columnSum e K) K=0 then K else K+1)=W at width
  rw [zero] at width
  change K=W at width
  exact ⟨modeZero,width⟩

theorem lower_first_source_predecessors
    (Z : Nat) (allowed : Z=10 ∨ Z=11 ∨ Z=15 ∨ Z=16) :
    prefixPredecessors [5,3,0,10,9,Z]=[[2,11,9,14,14,(Z-1)/2]] := by
  rcases allowed with rfl | rfl | rfl | rfl
  all_goals decide

#print axioms lower_first_source_predecessors

theorem lower_second_four_source_predecessors
    (Z : Nat) (allowed : Z=5 ∨ Z=6) :
    prefixPredecessors [5,3,0,15,4,Z]=[[2,11,9,17,1,Z+7]] := by
  rcases allowed with rfl | rfl
  all_goals decide

#print axioms lower_second_four_source_predecessors

theorem lower_second_nine_source_predecessors
    (Z : Nat) (allowed : Z=5 ∨ Z=6) :
    prefixPredecessors [5,3,0,15,9,Z]=
      [[2,11,9,17,4,Z/2],[2,11,9,17,9,2]] := by
  rcases allowed with rfl | rfl
  all_goals decide

#print axioms lower_second_nine_source_predecessors

theorem actual_lower_first_two_steps
    (t W : Nat) (d : Nat → Nat) (Y n : Nat)
    (room : 7≤W) (can : Canonical (orbit 196 t) d W)
    (lo : 2≤Y) (hi : Y≤4) (hn : n<2)
    (word : wordPrefix (columnSum d W) 6=[10,6,1,1,0,Y+9*n]) :
    ∃ e f : Nat → Nat,
      PreviousColumnRow t W d e W 0 ∧
      wordPrefix (columnSum e W) 6=[5,3,0,10,9,9+(Y+9*n+1)/2] ∧
      PreviousColumnRow (t-1) W e f W 0 ∧
      wordPrefix (columnSum f W) 6=[2,11,9,14,14,(9+(Y+9*n+1)/2-1)/2] ∧
      2≤t := by
  let Z : Nat := 9+(Y+9*n+1)/2
  obtain ⟨e,K,mode,history,sourceRoom,member⟩ :=
    actual_previous_six t W d room can
  rw [word,lower_first_predecessors Y n lo hi hn] at member
  have eword := List.mem_singleton.mp member
  change wordPrefix (columnSum e K) 6=[5,3,0,10,9,Z] at eword
  have ehead := congrArg (fun xs : List Nat => xs.getD 0 0) eword
  change columnSum e K 0=5 at ehead
  obtain ⟨modeZero,widthSame⟩ := supplied_small_head_nongrowing
    t W d e K mode history sourceRoom (by omega)
  subst mode
  subst K
  obtain ⟨f,J,nextMode,nextHistory,nextRoom,nextMember⟩ :=
    actual_previous_six (t-1) W e room history.1
  have allowed : Z=10 ∨ Z=11 ∨ Z=15 ∨ Z=16 := by
    dsimp [Z]
    omega
  rw [eword,lower_first_source_predecessors Z allowed] at nextMember
  have fword := List.mem_singleton.mp nextMember
  have fhead := congrArg (fun xs : List Nat => xs.getD 0 0) fword
  change columnSum f J 0=2 at fhead
  obtain ⟨nextModeZero,nextWidthSame⟩ := supplied_small_head_nongrowing
    (t-1) W e f J nextMode nextHistory nextRoom (by omega)
  subst nextMode
  subst J
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    (t-1) W e (by omega) history.1
  refine ⟨e,f,history,?_,nextHistory,?_,?_⟩
  · simpa [Z] using eword
  · simpa [Z] using fword
  · omega

#print axioms actual_lower_first_two_steps

theorem remaining_lower_heads_invariant :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [2,11,9])=some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [1,5,9])=some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [1,5,14])=some 0 := by
  decide

#print axioms remaining_lower_heads_invariant

end P196.Actual196NongrowthAdjacency.H59994LowerTwoStepHistory
