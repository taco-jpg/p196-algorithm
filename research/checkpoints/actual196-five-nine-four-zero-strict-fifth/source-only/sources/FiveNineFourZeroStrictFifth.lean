import P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingEarlierContradiction

/-! SOURCE_ONLY_UNCOMPILED. Reuse the accepted SAME-history contradiction.
The full original fifth-selection tuple remains the first conjunct.
The new interval identity uses the original folded emission equation. -/
namespace P196.Actual196NongrowthAdjacency.FiveNineFourZeroStrictFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization SevenColumn
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingEarlierHistory
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingEarlierContradiction
set_option autoImplicit false
set_option Elab.async false

theorem actual_fourteen_thirteen_nine_nine_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[14,13,9,9,18]) :
    False := by
  exact supplied_earlier_history_impossible t L d
    (actual_fourteen_thirteen_nine_nine_eighteen_history t L d room can word)

theorem same_growing_fifth_strict_selected
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameGrowingFour t L K d e) :
    (SameGrowingFour t L K d e ∧
      wordPrefix (columnSum e K) 4=[14,13,9,9] ∧
      OverflowTail [9,4,0] (segment (columnSum e K) 1 3) 14 1 1 ∧
      5≤K ∧
      DecimalDigits.carry (columnSum e K) (K-4)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-5)<2 ∧
      forwardPrefix (wordPrefix (columnSum e K) 5)
        (DecimalDigits.carry (columnSum e K) (K-5))=
        wordPrefix (columnSum d L) 5 ∧
      columnSum d L 4≤9 ∧
      (columnSum d L 4=9 → columnSum e K 4=18)) ∧
    columnSum d L 4≤8 ∧
    9≤columnSum e K 4 ∧ columnSum e K 4≤17 ∧
    columnSum e K 4=columnSum d L 4+9 := by
  have retained := same_growing_fifth_selected t L K d e history
  have copy := retained
  obtain ⟨_keep,source,_tail,wide,upper,inner,_forward,bound,_nine⟩ := copy
  have notNine : columnSum d L 4≠9 := by
    intro nine
    exact same_growing_fifth_nine_earlier_impossible t L K d e history nine
  have strict : columnSum d L 4≤8 := by omega
  have old := history
  obtain ⟨_canD,canE,_room,join,_width,columns,mode,_word⟩ := old
  have ad := canonical_admissible _ _ _ canE
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) source
  change columnSum e K 0=14 at h0
  change columnSum e K 1=13 at h1
  change columnSum e K 2=9 at h2
  change columnSum e K 3=9 at h3
  have lower : DecimalDigits.carry (columnSum e K) 4=1 := by
    change (columnSum e K 3+(columnSum e K 2+
      (columnSum e K 1+(columnSum e K 0+0)/10)/10)/10)/10=1
    rw [h0,h1,h2,h3]
  have reverse := (folded_carry_transition (columnSum e K) K 4
    (by omega) ad.2.2.2.1).2
  have idx : K-1-4=K-5 := by omega
  rw [idx,upper] at reverse
  have small := ad.2.2.1 4 (by omega)
  have atLeastNine : 9≤columnSum e K 4 := by omega
  have delayed := folded_delay_update (columnSum e K) K 3
    (by omega) ad.2.2.2.1
  change extended (columnSum e K) K (K-4)=
    (columnSum e K 3+DecimalDigits.carry (columnSum e K) (K-4))%10 at delayed
  rw [h3,upper] at delayed
  change extended (columnSum e K) K (K-4)=0 at delayed
  have emission := folded_emission_overflow (columnSum e K) K 4
    (by omega) mode
  rw [columns 4 (by omega),lower,delayed] at emission
  change columnSum d L 4=(columnSum e K 4+1)%10 at emission
  have division := Nat.mod_add_div (columnSum e K 4+1) 10
  have exactShift : columnSum e K 4=columnSum d L 4+9 := by omega
  exact ⟨retained,strict,atLeastNine,by omega,exactShift⟩

#print axioms actual_fourteen_thirteen_nine_nine_eighteen_impossible
#print axioms same_growing_fifth_strict_selected
end P196.Actual196NongrowthAdjacency.FiveNineFourZeroStrictFifth
