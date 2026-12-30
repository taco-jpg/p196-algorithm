import P196.BulkCarryArithmetic.Examples.Table

/-! The three literal cycles in REPORT_204 Theorem 6, with complete actual
carry tables, arbitrary-duration evolution and exact spatial/temporal periods. -/

namespace PaperBulkExamples

open PaperBulkFixedPoints PaperMixedCarries

def cycle3 : Table := {
  width := 3, period := 4
  words := [[2,9,7],[4,18,14],[10,17,9],[2,16,0]]
  clocks := [false,false,false,true]
  lows := [[0,0,0],[1,0,1],[1,1,1],[0,0,1]]
  highs := [[0,0,0],[0,1,1],[1,1,1],[0,1,0]]
}

def cycle4A : Table := {
  width := 4, period := 4
  words := [[3,10,15,8],[7,1,11,17],[15,8,3,10],[11,17,7,1]]
  clocks := [false,true,false,true]
  lows := [[0,0,1,1],[1,0,0,1],[1,1,0,0],[0,1,1,0]]
  highs := [[0,1,1,0],[0,0,1,1],[1,0,0,1],[1,1,0,0]]
}

def cycle4B : Table := {
  width := 4, period := 10
  words := [[2,3,4,3],[4,6,8,6],[8,12,16,12],[11,11,10,10],[4,4,2,2],[6,8,6,4],[12,16,12,8],[5,14,5,18],[14,10,10,14],[10,2,2,10]]
  clocks := [false,false,true,false,true,false,false,true,false,true]
  lows := [[0,0,0,0],[0,0,0,0],[1,0,1,1],[1,1,1,1],[0,0,0,0],[0,0,0,0],[0,1,1,1],[1,0,1,0],[1,1,1,1],[1,1,0,0]]
  highs := [[0,0,0,0],[0,0,0,0],[0,1,1,1],[1,1,1,1],[0,0,0,0],[0,0,0,0],[1,1,1,0],[0,1,0,1],[1,1,1,1],[1,0,0,1]]
}

def sample (j : Fin 3) : Table :=
  if j.val=0 then cycle3 else if j.val=1 then cycle4A else cycle4B

theorem examples_checked : ∀ j : Fin 3, (sample j).Checked := by
  unfold Table.Checked LocalCheck
  decide +kernel

theorem examples_distinct : ∀ j : Fin 3, (sample j).Distinct := by
  unfold Table.Distinct
  decide +kernel

theorem examples_spatially_primitive : ∀ j : Fin 3, (sample j).SpatiallyPrimitive := by
  unfold Table.SpatiallyPrimitive
  decide +kernel

/-- All three displayed cycles repeat through actual cyclic carries at
 every natural time, without a finite replay horizon. -/
theorem examples_actual_steps (j : Fin 3) (t : Nat) :
    CyclicStep (sample j).width ((sample j).clock t)
      ((sample j).coefficients t) ((sample j).coefficients (t+1))
      ((sample j).low t) ((sample j).high t) :=
  (sample j).actual_step (examples_checked j) t

theorem examples_exact_returns (j : Fin 3) (t : Nat) :
    (sample j).coefficients t=(sample j).coefficients 0 ↔ (sample j).period ∣ t :=
  (sample j).returns_iff (examples_checked j) (examples_distinct j) t

theorem examples_exact_spatial_period (j : Fin 3) (t s : Nat)
    (h0 : 0<s) (hs : s<(sample j).width) :
    ¬ ∀ i, (sample j).coefficients t (i+(s:Int))=(sample j).coefficients t i :=
  (sample j).no_smaller_spatial_period (examples_checked j)
    (examples_spatially_primitive j) t s h0 hs

theorem displayed_periods :
    (sample 0).period=4 ∧ (sample 1).period=4 ∧ (sample 2).period=10 ∧
    (sample 0).width=3 ∧ (sample 1).width=4 ∧ (sample 2).width=4 := by
  decide +kernel

#print axioms examples_actual_steps
#print axioms examples_exact_returns
#print axioms examples_exact_spatial_period

end PaperBulkExamples
