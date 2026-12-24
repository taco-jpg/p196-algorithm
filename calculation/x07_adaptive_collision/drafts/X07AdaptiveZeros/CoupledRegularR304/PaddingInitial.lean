import P196.X07AdaptiveZeros.Application
import P196.X07AdaptiveZeros.ZeroInsertion

/-! The phase16 paired word for r=304+d is exactly the r=304 paired word
with d zeros inserted at the two symmetric fixed cuts 257 and 618-257.
The original literal phase table and its balancing identity are reused. -/
namespace X07AdaptiveZeros.CoupledRegularR304
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn ZeroInsertion
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem regular_columns_shape (r : Nat) (hr : 20≤r) :
    regularColumns r = digitAt
      (band [8,10,10,14,12,11,8,3] 0
        [5,13,13,10,9,9,10,13,13,5] 0
        [3,8,11,12,14,10,10,8] (r-8)) := by
  unfold regularColumns
  rw [←balanced_phase 16 r (by omega) hr]
  exact congrArg digitAt (row_pairs (balancedRow 16) r (by decide))

private theorem regular_columns_piecewise (r i : Nat) (hr : 20≤r) :
    regularColumns r i =
      if i<8 then digitAt [8,10,10,14,12,11,8,3] i
      else if i<r then 0
      else if i<r+10 then digitAt [5,13,13,10,9,9,10,13,13,5] (i-r)
      else if i<2*r+2 then 0
      else digitAt [3,8,11,12,14,10,10,8] (i-(2*r+2)) := by
  rw [regular_columns_shape r hr]
  simp only [band,digitAt_append,digitAt_replicate_all,
    List.length_cons,List.length_nil,List.length_replicate,Nat.reduceAdd,ite_self]
  repeat' (first | rfl | omega | (congr 1 <;> omega) | split)

theorem regular_columns_initial_insertion (d : Nat) :
    regularColumns (304+d) =
      insertZeros (insertZeros (regularColumns 304) 257 d) (361+d) d := by
  funext i
  simp only [insertZeros,regular_columns_piecewise (304+d) i (by omega),
    regular_columns_piecewise 304,show 20≤(304:Nat) by omega,
    Nat.reduceAdd,Nat.reduceMul]
  repeat' (first | rfl | omega | (congr 1 <;> omega) | split)

#print axioms regular_columns_initial_insertion
end X07AdaptiveZeros.CoupledRegularR304
