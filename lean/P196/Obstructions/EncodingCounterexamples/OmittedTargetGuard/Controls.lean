import P196.Periodic.Rec0.UniversalPump.Iteration
namespace TsatOmittedTarget
open Agent120.Neutral LatticeBand P8UniversalPump
set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-! Exact arithmetic controls for tsat.py's omitted-target guard.
The negative one-step target is wrong; the eight-step long-centre target is exact.
These are finite functional controls, not a full encoder soundness theorem,
return witness, or conclusion about the T160/C50 target. -/
def source : List Nat := [17, 5, 0, 1, 13, 4, 14, 12, 9, 8, 15, 16, 17, 13, 17, 9, 1, 4, 4, 11, 8, 16, 0, 9, 14, 11, 9, 11, 6, 13, 18, 9, 4, 7, 17, 15, 9, 7, 13, 17, 3, 1, 13, 17, 11, 14, 3, 18, 1, 2, 0, 7, 3, 14, 12, 15, 9, 7, 13, 0, 0, 13, 7, 9, 15, 12, 14, 3, 7, 0, 2, 1, 18, 3, 14, 11, 17, 13, 1, 3, 17, 13, 7, 9, 15, 17, 7, 4, 9, 18, 13, 6, 11, 9, 11, 14, 9, 0, 16, 8, 11, 4, 4, 1, 9, 17, 13, 17, 16, 15, 8, 9, 12, 14, 4, 13, 1, 0, 5, 17]
def actual : List Nat := [8, 13, 5, 1, 5, 8, 9, 8, 2, 18, 14, 13, 15, 12, 12, 7, 11, 5, 8, 6, 10, 15, 7, 10, 4, 7, 2, 2, 8, 10, 13, 8, 14, 11, 15, 14, 5, 17, 11, 12, 11, 4, 5, 12, 10, 7, 8, 12, 10, 3, 2, 7, 10, 8, 8, 9, 5, 17, 11, 4, 0, 4, 11, 17, 5, 9, 8, 8, 10, 7, 2, 3, 10, 12, 8, 7, 10, 12, 5, 4, 11, 12, 11, 17, 5, 14, 15, 11, 14, 8, 13, 10, 8, 2, 2, 7, 4, 10, 7, 15, 10, 6, 8, 5, 11, 7, 12, 12, 15, 13, 14, 18, 2, 8, 9, 8, 5, 1, 5, 13, 8]
def target : List Nat := [17, 5, 0, 1, 13, 4, 14, 12, 9, 8, 15, 16, 17, 13, 17, 9, 1, 4, 4, 11, 8, 16, 0, 9, 14, 11, 9, 11, 6, 13, 18, 9, 4, 7, 17, 15, 9, 7, 13, 12, 11, 4, 5, 12, 10, 7, 8, 12, 10, 3, 2, 7, 10, 8, 8, 9, 5, 17, 11, 4, 0, 4, 11, 17, 5, 9, 8, 8, 10, 7, 2, 3, 10, 12, 8, 7, 10, 12, 5, 4, 11, 12, 13, 7, 9, 15, 17, 7, 4, 9, 18, 13, 6, 11, 9, 11, 14, 9, 0, 16, 8, 11, 4, 4, 1, 9, 17, 13, 17, 16, 15, 8, 9, 12, 14, 4, 13, 1, 0, 5, 17]
theorem source_value : val 10 source = 1750235529967847914519610520174894885984732482448120745359830138063437022845283148380677509372024916914420848759034531067 := by decide +kernel
theorem exact_pair_step : wordStep source = actual := by decide +kernel
theorem ordinary_step_value : step 10 (val 10 source) = 9351589839546328158715804722913952646823146307930328088968140527598907241288125523276562494082275086068618336458289851638 := by decide +kernel
theorem full_target_mismatch : wordStep source ≠ target := by decide +kernel

def channelEquality (a b : Fin 19) : Bool :=
  (List.range 19).all fun x =>
    (!(x == a.val) || (x == b.val)) && ((x == a.val) || !(x == b.val))
theorem all_nineteen_equality_channels :
    ∀ a b : Fin 19, channelEquality a b = true ↔ a = b := by decide +kernel

#print axioms source_value
#print axioms exact_pair_step
#print axioms ordinary_step_value
#print axioms full_target_mismatch
#print axioms all_nineteen_equality_channels
def positiveTarget : List Nat := [17, 5, 0, 1, 13, 4, 14, 12, 9, 8, 15, 16, 17, 13, 17, 9, 1, 4, 4, 11, 8, 16, 0, 9, 14, 11, 9, 11, 6, 13, 18, 9, 4, 7, 17, 15, 9, 7, 13, 17, 3, 1, 13, 17, 11, 14, 3, 18, 1, 2, 0, 7, 3, 14, 12, 15, 9, 6, 8, 1, 7, 4, 4, 7, 1, 8, 6, 9, 15, 12, 14, 3, 7, 0, 2, 1, 18, 3, 14, 11, 17, 13, 1, 3, 17, 13, 7, 9, 15, 17, 7, 4, 9, 18, 13, 6, 11, 9, 11, 14, 9, 0, 16, 8, 11, 4, 4, 1, 9, 17, 13, 17, 16, 15, 8, 9, 12, 14, 4, 13, 1, 0, 5, 17]
theorem exact_eight_step_positive : wordIter 8 source = positiveTarget := by decide +kernel
#print axioms exact_eight_step_positive
def badCentre : List Nat := [12, 11, 4, 5, 12, 10, 7, 8, 12, 10, 3, 2, 7, 10, 8, 8, 9, 5, 17, 11, 4, 0, 4, 11, 17, 5, 9, 8, 8, 10, 7, 2, 3, 10, 12, 8, 7, 10, 12, 5, 4, 11, 12]
def positiveCentre : List Nat := [17, 3, 1, 13, 17, 11, 14, 3, 18, 1, 2, 0, 7, 3, 14, 12, 15, 9, 6, 8, 1, 7, 4, 4, 7, 1, 8, 6, 9, 15, 12, 14, 3, 7, 0, 2, 1, 18, 3, 14, 11, 17, 13, 1, 3, 17]
theorem source_is_rec0_template : source = template 0 1 [0,0] := by decide +kernel
theorem bad_target_shape : target = template 0 0 badCentre := by decide +kernel
theorem positive_target_shape : positiveTarget = template 0 0 positiveCentre := by decide +kernel
#print axioms source_is_rec0_template
#print axioms bad_target_shape
#print axioms positive_target_shape
end TsatOmittedTarget
