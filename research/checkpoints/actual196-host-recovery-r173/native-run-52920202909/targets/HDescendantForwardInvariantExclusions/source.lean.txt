import P196.Direct196Overflow.ForwardPrefix

/-! SOURCE_ONLY_UNCOMPILED.
The existing 4194-key invariant and its theorem for clocks at least100 are
imported unchanged. The early table contains only clocks0..99 of the actual
196 orbit. Its digit bounds, numeric steps, and all three lookups are checked
by ordinary Lean propositions. No inverse or forward graph is generated. -/
namespace P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection SevenColumn.Certificate
open SevenColumnKernel.PalindromeBridge
open Agent124.CodeCert Agent124.Forward
open Direct196Overflow.ForwardPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def ExcludedHeads : List (List Nat) :=
  [[10,15,10],[5,3,5],[5,7,15]]

private def earlyDigits : List (List Nat) :=
  [[6,9,1],
   [7,8,8],
   [5,7,6,1],
   [6,3,4,7],
   [3,8,7,3,1],
   [4,1,5,2,5],
   [9,3,0,4,9],
   [8,8,0,7,8,1],
   [9,6,8,7,6,0,1],
   [0,7,4,5,5,7,0,1],
   [1,7,1,1,1,2,8,1],
   [2,5,4,2,2,3,5,3],
   [5,0,8,4,4,7,0,6],
   [1,1,5,9,8,5,1,1,1],
   [2,2,6,4,7,5,7,2,2],
   [4,4,3,0,5,0,4,5,4],
   [8,9,7,0,0,1,7,9,8],
   [6,9,5,2,0,1,4,9,7,1],
   [7,6,5,7,1,1,6,4,7,8],
   [5,4,0,4,3,2,3,0,4,6,1],
   [6,0,5,4,6,4,6,4,4,0,7],
   [3,1,9,8,2,9,2,9,9,0,3,1],
   [4,4,9,7,2,2,2,2,8,0,5,4],
   [8,9,9,5,5,4,4,4,5,0,0,9],
   [7,0,0,1,0,9,8,9,0,0,0,8,1],
   [8,8,0,1,0,8,7,9,1,1,0,8,8],
   [6,7,1,2,1,7,5,8,2,2,0,6,7,1],
   [7,4,8,2,3,9,3,4,0,4,2,7,4,8],
   [5,9,5,5,7,9,7,7,9,7,4,5,9,5,1],
   [6,4,5,1,2,7,7,5,7,7,2,1,5,5,7],
   [3,0,1,3,4,4,5,1,5,5,5,2,0,0,4,1],
   [4,4,1,3,6,9,0,7,6,0,0,7,3,1,4,4],
   [8,8,2,6,3,0,1,3,4,1,9,3,7,2,8,8],
   [6,7,5,3,7,9,2,7,7,2,9,6,3,5,6,7,1],
   [7,4,2,9,0,6,2,0,5,0,2,6,1,9,1,5,8],
   [5,0,4,8,2,2,5,0,0,1,4,2,2,8,4,9,5,1],
   [6,5,3,3,1,5,7,4,1,1,4,7,4,0,3,4,6,6],
   [2,2,8,6,1,9,4,9,2,2,8,4,0,2,6,7,1,3,1],
   [3,5,9,3,8,1,5,3,1,5,0,4,5,1,8,3,0,6,3],
   [6,1,0,7,6,3,0,8,1,0,2,7,0,3,6,7,9,1,7],
   [3,3,9,4,3,7,0,5,4,0,3,5,1,6,2,5,0,3,3,1],
   [4,6,2,5,8,9,6,6,9,3,3,9,6,6,9,8,4,2,7,4],
   [8,3,5,9,6,9,3,3,9,7,6,8,3,3,9,7,0,5,3,9],
   [7,7,0,0,4,9,7,6,7,4,4,8,7,6,8,4,0,1,7,7,1],
   [8,4,8,1,4,3,6,3,5,3,9,2,5,3,6,4,5,1,7,4,9],
   [7,9,5,3,9,7,2,7,0,6,8,6,0,7,2,8,9,2,5,9,7,1],
   [8,6,5,9,1,7,1,0,8,6,4,5,7,7,9,0,7,2,9,4,7,9],
   [7,4,0,9,4,4,2,9,5,4,0,0,4,6,0,2,4,4,8,0,4,8,1],
   [8,2,5,9,2,9,6,1,6,0,5,0,4,0,6,1,7,8,2,0,5,2,9],
   [7,5,0,0,5,7,4,3,2,1,9,0,9,0,2,3,3,8,5,9,0,5,7,1],
   [8,2,6,0,4,3,3,7,5,3,9,9,9,9,3,5,6,2,3,5,1,5,2,9],
   [7,5,1,2,9,6,5,3,1,7,8,9,9,9,7,0,4,6,6,9,1,1,5,7,1],
   [8,2,7,3,0,6,2,0,6,7,5,9,9,9,6,8,5,9,1,6,1,4,6,2,9],
   [7,5,3,8,1,2,4,9,1,6,2,9,9,9,2,6,2,0,4,2,2,7,3,5,7,1],
   [8,2,9,1,9,4,6,3,2,8,8,1,9,9,2,9,8,1,3,7,4,8,1,9,2,9],
   [7,5,8,3,7,9,3,7,3,6,8,4,8,9,4,7,7,4,6,3,9,7,3,8,5,7,1],
   [8,2,4,2,1,7,3,1,0,1,6,2,3,9,3,2,6,1,0,1,3,7,1,2,4,3,9],
   [7,6,8,4,2,4,7,2,0,2,2,5,6,8,7,4,2,3,0,2,6,4,3,4,8,5,7,1],
   [8,3,4,3,7,7,1,9,2,2,5,7,0,6,6,1,8,5,2,2,8,1,8,6,2,4,4,9],
   [7,8,8,5,3,6,3,7,5,4,0,6,2,2,3,2,5,1,5,4,7,3,5,4,6,8,7,7,1],
   [8,5,6,4,0,1,9,0,3,9,5,7,7,4,6,4,7,7,5,8,2,1,9,0,0,4,6,6,9],
   [7,2,3,9,0,1,8,2,5,7,1,5,5,9,2,9,4,5,1,8,6,1,8,2,0,8,2,2,8,1],
   [8,0,6,1,9,1,0,1,7,3,0,7,0,4,2,2,4,1,7,9,3,7,0,1,2,8,1,6,0,9],
   [7,1,2,3,7,4,1,1,4,7,9,4,2,8,4,4,8,1,4,0,7,4,2,1,3,7,3,2,1,7,1],
   [8,8,3,5,0,2,5,2,6,1,7,5,6,9,2,9,2,0,7,4,6,2,7,2,4,1,1,6,3,8,8],
   [6,7,7,1,2,3,9,4,3,4,3,0,4,0,5,8,5,9,3,0,4,4,3,5,9,3,1,1,7,6,7,1],
   [7,4,4,9,3,4,2,4,9,7,7,4,4,3,4,4,4,5,4,4,4,7,7,8,3,3,5,3,8,3,5,8],
   [5,0,8,7,7,9,5,7,7,5,5,9,8,7,9,8,8,9,7,8,8,4,5,8,8,5,9,6,7,8,9,5,1],
   [6,5,7,6,5,6,5,3,6,4,1,4,7,6,7,8,7,8,7,6,7,4,1,4,6,3,5,6,5,6,8,6,6],
   [2,2,6,3,1,3,1,7,2,9,2,8,4,3,5,7,5,7,5,3,5,9,2,8,2,7,0,3,1,3,6,2,3,1],
   [3,5,8,9,4,4,4,7,9,1,1,1,4,9,8,2,3,3,3,9,8,3,1,1,2,0,8,4,4,4,9,8,5,3],
   [6,0,7,9,9,8,8,5,0,4,2,2,7,7,8,6,6,6,5,7,8,8,2,2,3,9,5,9,8,8,8,7,1,7],
   [3,2,4,8,8,7,8,1,0,8,4,4,5,6,6,2,3,3,2,6,6,6,5,4,7,9,0,8,7,8,8,5,2,3,1],
   [4,5,6,3,7,6,6,0,1,7,2,9,0,3,3,9,5,6,5,8,2,3,1,9,1,8,1,9,5,6,7,4,7,5,4],
   [8,0,4,8,4,3,2,0,3,5,4,8,2,6,5,7,1,3,1,8,6,6,1,8,4,5,3,9,1,3,5,8,3,1,9],
   [7,2,7,6,0,7,3,9,6,0,9,6,4,2,2,6,3,6,2,5,2,3,4,6,9,0,7,9,3,6,9,6,8,1,7,1],
   [8,9,8,4,7,6,0,3,6,8,9,5,1,7,5,8,8,8,8,8,8,5,6,0,6,0,8,5,3,0,7,7,4,9,9,8],
   [6,9,8,9,4,4,1,6,1,7,0,2,2,3,1,7,7,7,7,7,7,1,4,2,1,0,7,2,7,0,3,5,9,7,9,7,1],
   [7,6,8,7,4,0,5,6,8,9,7,2,3,5,5,8,4,5,5,5,5,9,5,5,3,2,7,9,8,6,4,9,3,7,8,7,8],
   [5,4,7,5,8,9,9,2,7,9,5,5,6,0,1,8,0,1,1,1,0,8,1,1,7,4,4,9,7,3,0,0,8,4,7,4,6,1],
   [6,0,2,3,3,8,0,3,0,7,5,0,1,8,2,9,8,1,2,2,1,8,9,2,7,0,0,5,7,1,3,9,7,3,3,2,1,7],
   [3,2,4,6,6,5,0,7,1,4,1,1,1,5,5,8,7,3,4,4,2,6,9,5,5,2,0,0,5,2,6,9,5,7,6,4,1,3,1],
   [4,5,5,0,3,3,6,6,8,6,6,1,1,7,0,4,7,0,7,8,6,9,6,4,1,8,1,1,6,6,7,6,6,2,3,1,6,5,4],
   [8,0,2,2,6,5,2,3,6,3,3,3,2,5,2,8,3,0,4,7,4,0,4,9,1,5,3,2,2,3,6,3,3,6,6,1,1,1,9],
   [7,2,3,3,2,2,6,6,2,7,5,5,5,0,4,7,8,0,8,4,9,0,7,7,4,0,6,5,5,6,2,7,5,1,3,4,3,1,7,1],
   [8,9,4,6,6,5,7,1,0,0,2,1,1,7,4,1,6,8,8,3,4,9,7,5,2,5,6,0,1,2,0,0,2,8,5,6,6,4,9,8],
   [6,9,9,2,3,1,6,4,0,0,4,2,1,3,0,4,1,6,8,8,7,7,6,2,4,9,3,2,2,4,0,0,3,5,1,3,3,9,8,7,1],
   [7,6,8,2,7,4,7,9,3,0,4,6,3,5,3,3,6,8,4,6,5,6,5,9,5,3,4,5,3,6,4,0,3,9,7,4,6,1,8,7,8],
   [5,4,7,4,3,9,4,9,7,0,8,2,7,0,8,6,1,8,0,3,1,3,0,8,2,7,7,0,7,2,9,0,6,8,5,9,3,4,6,4,6,1],
   [6,0,2,1,8,2,4,5,6,7,8,1,0,8,8,3,9,0,9,3,4,4,3,8,0,9,3,9,7,9,1,9,6,5,5,4,3,8,0,2,1,7],
   [3,2,4,1,6,6,8,0,2,4,8,3,9,5,8,7,8,1,7,7,8,8,6,7,1,8,7,7,6,0,3,7,4,2,1,9,5,6,2,4,1,3,1],
   [4,5,5,5,8,2,4,0,4,6,2,1,3,6,4,5,6,0,9,4,5,7,5,5,9,9,5,5,5,6,2,1,3,7,3,9,3,3,9,5,5,5,4],
   [8,0,1,1,8,6,7,9,7,3,6,2,5,2,0,1,2,0,9,0,1,5,1,0,9,0,2,1,0,3,6,2,5,3,8,9,7,5,7,1,1,1,9],
   [7,2,2,2,5,2,5,9,6,7,1,5,1,6,0,2,4,0,8,1,2,0,3,0,8,1,4,2,0,5,1,5,1,7,5,9,5,2,6,3,2,1,7,1],
   [8,9,3,4,8,8,7,4,6,3,9,6,6,7,5,2,6,4,9,9,2,3,3,2,9,9,4,6,2,5,7,6,6,8,2,6,5,8,8,8,4,3,9,8],
   [6,9,7,8,6,7,6,0,3,6,7,3,3,5,1,5,2,9,8,9,5,6,6,4,8,9,9,2,5,0,5,3,3,8,6,2,0,6,7,7,9,6,8,7,1],
   [7,6,6,5,6,5,4,7,3,8,3,2,7,8,6,5,7,1,8,9,4,1,3,1,4,9,8,2,8,5,6,8,6,1,4,9,3,6,3,5,6,5,6,7,8],
   [5,4,3,1,3,1,8,3,7,7,8,3,3,7,3,1,6,4,6,9,9,2,6,2,8,8,7,4,5,1,3,7,4,4,7,7,7,3,8,0,3,1,3,4,6,1],
   [6,0,8,4,4,4,8,1,1,5,6,1,8,1,1,5,7,9,0,7,8,1,9,8,0,8,7,1,0,8,4,0,2,8,0,6,5,1,2,9,4,4,4,7,0,7],
   [3,1,5,9,8,8,7,4,2,0,3,2,6,4,1,9,5,0,2,4,7,2,7,8,2,6,5,2,9,5,0,2,3,6,2,2,1,3,3,7,9,8,8,5,1,3,1]]

private def earlyWidth (t : Fin 100) : Nat :=
  (earlyDigits.getD t.val []).length

private def earlyDigit (t : Fin 100) (i : Nat) : Nat :=
  (earlyDigits.getD t.val []).getD i 0

private def earlyNumber (t : Fin 100) : Nat :=
  value (earlyDigit t) (earlyWidth t)

private theorem early_rows_checked :
    ∀ t : Fin 100, 3≤earlyWidth t ∧
      (∀ i : Fin (earlyWidth t), earlyDigit t i.val≤9) ∧
      0<earlyDigit t (earlyWidth t-1) := by
  decide

private theorem early_initial_checked :
    earlyNumber ⟨0,by decide⟩=196 := by decide

private theorem early_step_checked :
    ∀ t : Fin 99,
      step (earlyNumber ⟨t.val,Nat.lt_trans t.isLt (by decide : 99<100)⟩)=
        earlyNumber ⟨t.val+1,Nat.succ_lt_succ t.isLt⟩ := by
  decide

private theorem early_prefix_checked :
    ∀ t : Fin 100,
      wordPrefix (columnSum (earlyDigit t) (earlyWidth t)) 3∉ExcludedHeads := by
  decide

private theorem early_canonical (t : Fin 100) :
    Canonical (earlyNumber t) (earlyDigit t) (earlyWidth t) := by
  have row := early_rows_checked t
  refine ⟨Nat.lt_of_lt_of_le (by decide : 0<3) row.1,?_,row.2.2,rfl⟩
  intro i hi
  exact row.2.1 ⟨i,hi⟩

private theorem early_number_eq_orbit (t : Nat) :
    ∀ ht : t<100, earlyNumber ⟨t,ht⟩=orbit 196 t := by
  induction t with
  | zero =>
      intro ht
      exact early_initial_checked
  | succ t ih =>
      intro ht
      have h99 : t<99 := Nat.lt_of_succ_lt_succ ht
      have h100 : t<100 := Nat.lt_trans h99 (by decide : 99<100)
      have edge := early_step_checked ⟨t,h99⟩
      change step (earlyNumber ⟨t,h100⟩)=earlyNumber ⟨t+1,ht⟩ at edge
      exact edge.symm.trans (congrArg step (ih h100))

private theorem early_actual_impossible
    (t W : Nat) (d : Nat → Nat) (ht : t<100)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3∈ExcludedHeads) : False := by
  let ix : Fin 100 := ⟨t,ht⟩
  have ecan : Canonical (orbit 196 t) (earlyDigit ix) (earlyWidth ix) := by
    have old := early_canonical ix
    have number := early_number_eq_orbit t ht
    change earlyNumber ix=orbit 196 t at number
    rw [number] at old
    exact old
  obtain ⟨same,digits⟩ := canonical_unique can ecan
  have width : 3≤W := by
    rw [same]
    exact (early_rows_checked ix).1
  have positive : 0<W := Nat.lt_of_lt_of_le (by decide : 0<3) width
  have reflectedLt (j : Nat) : W-1-j<W :=
    Nat.lt_of_le_of_lt (Nat.sub_le (W-1) j)
      (Nat.sub_lt positive (by decide : 0<1))
  have columns : ∀ j, j<W →
      columnSum d W j=columnSum (earlyDigit ix) (earlyWidth ix) j := by
    intro j hj
    change d j+d (W-1-j)=earlyDigit ix j+earlyDigit ix (earlyWidth ix-1-j)
    rw [digits j hj,digits (W-1-j) (reflectedLt j),same]
  have prefEq : wordPrefix (columnSum d W) 3=
      wordPrefix (columnSum (earlyDigit ix) (earlyWidth ix)) 3 := by
    change [columnSum d W 0,columnSum d W 1,columnSum d W 2]=
      [columnSum (earlyDigit ix) (earlyWidth ix) 0,
       columnSum (earlyDigit ix) (earlyWidth ix) 1,
       columnSum (earlyDigit ix) (earlyWidth ix) 2]
    rw [columns 0 (Nat.lt_of_lt_of_le (by decide : 0<3) width),
      columns 1 (Nat.lt_of_lt_of_le (by decide : 1<3) width),
      columns 2 (Nat.lt_of_lt_of_le (by decide : 2<3) width)]
  rw [prefEq] at word
  exact early_prefix_checked ix word

private theorem excluded_head_lookups :
    lookupC Agent124.FwdW3.fset (wordCode [10,15,10])=none ∧
    lookupC Agent124.FwdW3.fset (wordCode [5,3,5])=none ∧
    lookupC Agent124.FwdW3.fset (wordCode [5,7,15])=none := by
  decide

private theorem selected_lookup (w : List Nat) (hw : w∈ExcludedHeads) :
    lookupC Agent124.FwdW3.fset (wordCode w)=none := by
  simp only [ExcludedHeads,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with first|second|third
  · rw [first]
    exact excluded_head_lookups.1
  · rw [second]
    exact excluded_head_lookups.2.1
  · rw [third]
    exact excluded_head_lookups.2.2

theorem actual_selected_h_descendant_head_impossible
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3∈ExcludedHeads) : False := by
  by_cases late : 100≤t
  · have member := (late_prefix_mem t W d can late).2
    have missing := selected_lookup (wordPrefix (columnSum d W) 3) word
    unfold Agent124.Forward.Mem at member
    rw [missing] at member
    exact Bool.false_ne_true member
  · exact early_actual_impossible t W d (Nat.lt_of_not_ge late) can word

theorem actual_ten_fifteen_ten_impossible
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[10,15,10]) : False := by
  apply actual_selected_h_descendant_head_impossible t W d can
  rw [word]
  decide

theorem actual_five_three_five_impossible
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[5,3,5]) : False := by
  apply actual_selected_h_descendant_head_impossible t W d can
  rw [word]
  decide

theorem actual_five_seven_fifteen_impossible
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[5,7,15]) : False := by
  apply actual_selected_h_descendant_head_impossible t W d can
  rw [word]
  decide

#print axioms actual_selected_h_descendant_head_impossible
#print axioms actual_ten_fifteen_ten_impossible
#print axioms actual_five_three_five_impossible
#print axioms actual_five_seven_fifteen_impossible

end P196.Actual196NongrowthAdjacency.HDescendantForwardInvariantExclusions
