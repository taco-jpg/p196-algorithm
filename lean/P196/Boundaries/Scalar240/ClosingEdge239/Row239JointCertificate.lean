import P196.Boundaries.Scalar240.Charges.JointChargeSupport

/-!
Exact finite certificate for the frozen width23 clock-zero row239 filter.
The original joined physical relation and the same-tuple modulo11 lift are
imported. Every forward/backward cache step is checked by kernel reduction
from the full input masks. The final support masks and exclusions are then
bound back to JointChargeSupport.supportedValues.

The frozen cursor is not advanced. These are necessary finite-domain
consequences conditional on the supplied domains and source charge, not a
cap-cycle witness, a global construction exclusion, or a P196 conclusion.
-/
namespace W20ScalarT240.Row239JointCertificate

open Agent2Exterior

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def width : Nat := 23
def sourceRow : Nat := 239
def targetRow : Nat := 0
def prescribedSourceCharge : Nat := 3
def physicalStarts : List Nat := List.range 4
def physicalEnds : List Nat := List.range 4

def originalCursorDomainSha256 : String := "555ce2a08047ea057bf11887aea669c3c2ce6b1d3fa064e777a4cee604564fbe"

def tupleFields : List String := ["q","lowBefore","lowDigit","lowAfter","highInward","highDigit","highOutward","targetCoefficient"]

def variableIds : List (List Nat) := [
  [5497,22296,11017,22297,28057,16537,28056,0],
  [5498,22297,11018,22298,28058,16538,28057,1],
  [5499,22298,11019,22299,28059,16539,28058,2],
  [5500,22299,11020,22300,28060,16540,28059,3],
  [5501,22300,11021,22301,28061,16541,28060,4],
  [5502,22301,11022,22302,28062,16542,28061,5],
  [5503,22302,11023,22303,28063,16543,28062,6],
  [5504,22303,11024,22304,28064,16544,28063,7],
  [5505,22304,11025,22305,28065,16545,28064,8],
  [5506,22305,11026,22306,28066,16546,28065,9],
  [5507,22306,11027,22307,28067,16547,28066,10],
  [5508,22307,11028,22308,28068,16548,28067,11],
  [5509,22308,11029,22309,28069,16549,28068,12],
  [5510,22309,11030,22310,28070,16550,28069,13],
  [5511,22310,11031,22311,28071,16551,28070,14],
  [5512,22311,11032,22312,28072,16552,28071,15],
  [5513,22312,11033,22313,28073,16553,28072,16],
  [5514,22313,11034,22314,28074,16554,28073,17],
  [5515,22314,11035,22315,28075,16555,28074,18],
  [5516,22315,11036,22316,28076,16556,28075,19],
  [5517,22316,11037,22317,28077,16557,28076,20],
  [5518,22317,11038,22318,28078,16558,28077,21],
  [5519,22318,11039,22319,28079,16559,28078,22]
]

def variableNames : List (List String) := [
  ["x_239_0","c_239_0","u_239_0","c_239_1","h_239_1","v_239_0","h_239_0","x_0_0"],
  ["x_239_1","c_239_1","u_239_1","c_239_2","h_239_2","v_239_1","h_239_1","x_0_1"],
  ["x_239_2","c_239_2","u_239_2","c_239_3","h_239_3","v_239_2","h_239_2","x_0_2"],
  ["x_239_3","c_239_3","u_239_3","c_239_4","h_239_4","v_239_3","h_239_3","x_0_3"],
  ["x_239_4","c_239_4","u_239_4","c_239_5","h_239_5","v_239_4","h_239_4","x_0_4"],
  ["x_239_5","c_239_5","u_239_5","c_239_6","h_239_6","v_239_5","h_239_5","x_0_5"],
  ["x_239_6","c_239_6","u_239_6","c_239_7","h_239_7","v_239_6","h_239_6","x_0_6"],
  ["x_239_7","c_239_7","u_239_7","c_239_8","h_239_8","v_239_7","h_239_7","x_0_7"],
  ["x_239_8","c_239_8","u_239_8","c_239_9","h_239_9","v_239_8","h_239_8","x_0_8"],
  ["x_239_9","c_239_9","u_239_9","c_239_10","h_239_10","v_239_9","h_239_9","x_0_9"],
  ["x_239_10","c_239_10","u_239_10","c_239_11","h_239_11","v_239_10","h_239_10","x_0_10"],
  ["x_239_11","c_239_11","u_239_11","c_239_12","h_239_12","v_239_11","h_239_11","x_0_11"],
  ["x_239_12","c_239_12","u_239_12","c_239_13","h_239_13","v_239_12","h_239_12","x_0_12"],
  ["x_239_13","c_239_13","u_239_13","c_239_14","h_239_14","v_239_13","h_239_13","x_0_13"],
  ["x_239_14","c_239_14","u_239_14","c_239_15","h_239_15","v_239_14","h_239_14","x_0_14"],
  ["x_239_15","c_239_15","u_239_15","c_239_16","h_239_16","v_239_15","h_239_15","x_0_15"],
  ["x_239_16","c_239_16","u_239_16","c_239_17","h_239_17","v_239_16","h_239_16","x_0_16"],
  ["x_239_17","c_239_17","u_239_17","c_239_18","h_239_18","v_239_17","h_239_17","x_0_17"],
  ["x_239_18","c_239_18","u_239_18","c_239_19","h_239_19","v_239_18","h_239_18","x_0_18"],
  ["x_239_19","c_239_19","u_239_19","c_239_20","h_239_20","v_239_19","h_239_19","x_0_19"],
  ["x_239_20","c_239_20","u_239_20","c_239_21","h_239_21","v_239_20","h_239_20","x_0_20"],
  ["x_239_21","c_239_21","u_239_21","c_239_22","h_239_22","v_239_21","h_239_21","x_0_21"],
  ["x_239_22","c_239_22","u_239_22","c_239_23","h_239_23","v_239_22","h_239_22","x_0_22"]
]

def inputMasks : List (List Nat) := [
  [256,1,256,1,2,512,1,131072],
  [2048,1,2,2,2,4,2,8],
  [1024,2,2,2,1,1,2,2],
  [64,2,128,1,1,64,1,8192],
  [256,1,256,1,2,512,1,131072],
  [32768,1,32,2,2,64,2,2048],
  [512,2,1,2,2,1,2,1],
  [1024,2,2,2,2,2,2,4],
  [523776,2,1023,2,3,1023,2,524287],
  [523776,2,1023,2,3,1023,3,524287],
  [16896,2,33,2,1,528,3,512],
  [2,2,4,1,1,2,1,8],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256]
]

def expectedMasks : List (List Nat) := [
  [256,1,256,1,2,512,1,131072],
  [2048,1,2,2,2,4,2,8],
  [1024,2,2,2,1,1,2,2],
  [64,2,128,1,1,64,1,8192],
  [256,1,256,1,2,512,1,131072],
  [32768,1,32,2,2,64,2,2048],
  [512,2,1,2,2,1,2,1],
  [1024,2,2,2,2,2,2,4],
  [523776,2,1023,2,3,1023,2,480597],
  [523776,2,1023,2,3,1023,3,520189],
  [16896,2,33,2,1,528,3,512],
  [2,2,4,1,1,2,1,8],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256],
  [16,1,16,1,1,16,1,256]
]

def savedFrameVariable : Nat := 8

def savedFrameNext : Nat := 5

def savedFrameValues : List Nat := [18,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]

def excludedTarget8 : List Nat := [1,3,5,7,9,11,13,15]

def excludedTarget9 : List Nat := [1,12]

private def forwardCache : List (List Nat) := [
  [0,1,2,3],
  [34],
  [35],
  [29],
  [4],
  [38],
  [23],
  [15],
  [19],
  [11,13,15,17,19,21,23,25,27,29,31,33,35,37,39,41,43,1,3],
  [9,11,5,7,1,3,41,43,37,39,33,35,29,31,25,27,21,23,17,19,19,13,15,9,11,5,7,1,3,41,43,37,39,33,35,29,31,25,27,21,23,17,19,13,15,9,11,5,7,1,3,41,43,37,39,33,35,29,31,25,27,21,23,17,19,13,15,9,11,5,7,1,3,41,43,37,39,33,35,29,31,25,27,21,23,17,19,13,15,9,11,5,7,1,3,41,43,37,39,33,35,29,31,25,27,21,23,17,19,13,15,9,11,5,7,1,3,41,43,37,39,33,35,29,31,25,27,21,23,17,19,13,15,9,11,5,7,1,3,41,43,37,39,33,35,29,31,25,27,21,23,17,19,13,15,9,11,5,7,1,3,41,43,37,39,33,35,29,31,25,27,21,23,17,19,13,15,9,11,5,7,1,3,41,43,37,39,33,35,29,31,25,27,21,23,17,19,13,15],
  [37,13,41,17,1,21,5,25,9,29,13,33,17,37,21,41,25,1,29,5,33,9],
  [40,0,4,8,12,16,20,24,28,32,36],
  [16,20,24,28,32,36,40,0,4,8,12],
  [28,32,36,40,0,4,8,12,16,20,24],
  [16,20,24,28,32,36,40,0,4,8,12],
  [28,32,36,40,0,4,8,12,16,20,24],
  [16,20,24,28,32,36,40,0,4,8,12],
  [28,32,36,40,0,4,8,12,16,20,24],
  [16,20,24,28,32,36,40,0,4,8,12],
  [28,32,36,40,0,4,8,12,16,20,24],
  [16,20,24,28,32,36,40,0,4,8,12],
  [28,32,36,40,0,4,8,12,16,20,24],
  [16,20,24,28,32,36,40,0,4,8,12]
]

private def backwardCache : List (List Nat) := [
  [0,4,8,12,16,20,24,28,32,36,40],
  [2,6,10,14,18,22,26,30,34,38,42],
  [3,7,11,15,19,23,27,31,35,39,43],
  [1,5,9,13,17,21,25,29,33,37,41],
  [0,4,8,12,16,20,24,28,32,36,40],
  [2,6,10,14,18,22,26,30,34,38,42],
  [3,7,11,15,19,23,27,31,35,39,43],
  [3,7,11,15,19,23,27,31,35,39,43],
  [3,3,3,3,3,3,3,3,3,3,3,7,7,7,7,7,7,7,7,7,7,7,11,11,11,11,11,11,11,11,11,11,15,15,15,15,15,15,15,15,15,15,19,19,19,19,19,19,19,19,19,19,19,23,23,23,23,23,23,23,23,23,23,23,27,27,27,27,27,27,27,27,27,27,27,31,31,31,31,31,31,31,31,31,31,31,35,35,35,35,35,35,35,35,35,35,35,39,39,39,39,39,39,39,39,39,39,39,43,43,43,43,43,43,43,43,43,43,43],
  [1,3,7,7,11,11,15,15,19,19,23,27,27,31,31,35,35,39,39,43],
  [9,35],
  [1],
  [40],
  [12],
  [40],
  [12],
  [40],
  [12],
  [40],
  [12],
  [40],
  [12],
  [40],
  [12,13,14,15]
]


/-- All eight frozen masks are retained without projecting either carry. -/
def allowed (j k v : Nat) : Bool :=
  ((inputMasks.getD j []).getD k 0).testBit v

private def fCache (j : Nat) : List Nat := forwardCache.getD j []
private def bCache (j : Nat) : List Nat := backwardCache.getD j []

private def cacheCheckB : Bool :=
  decide (fCache 0 = JointChargeSupport.startStates physicalStarts) &&
  decide (bCache width =
    JointChargeSupport.endStates physicalEnds prescribedSourceCharge) &&
  (List.range width).all fun j =>
    decide (N228OddRowSupport.advance
      JointChargeSupport.source JointChargeSupport.target
      (JointChargeSupport.layer allowed j) (fCache j) = fCache (j + 1)) &&
    decide (N228OddRowSupport.retreat
      JointChargeSupport.source JointChargeSupport.target
      (JointChargeSupport.layer allowed j) (bCache (j + 1)) = bCache j)

private theorem cache_check_verified : cacheCheckB = true := by decide +kernel

private theorem cache_boundary :
    fCache 0 = JointChargeSupport.startStates physicalStarts ∧
    bCache width =
      JointChargeSupport.endStates physicalEnds prescribedSourceCharge := by
  have h := cache_check_verified
  simp only [cacheCheckB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem cache_step (j : Nat) (hj : j < width) :
    N228OddRowSupport.advance JointChargeSupport.source JointChargeSupport.target
      (JointChargeSupport.layer allowed j) (fCache j) = fCache (j + 1) ∧
    N228OddRowSupport.retreat JointChargeSupport.source JointChargeSupport.target
      (JointChargeSupport.layer allowed j) (bCache (j + 1)) = bCache j := by
  have h := cache_check_verified
  simp only [cacheCheckB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hs

private theorem forward_from_cache (first n : Nat) (hn : first + n ≤ width) :
    N228OddRowSupport.forward JointChargeSupport.source JointChargeSupport.target
      (N228OddRowSupport.chainLayers (JointChargeSupport.layer allowed) first n)
      (fCache first) = fCache (first + n) := by
  induction n generalizing first with
  | zero => simp only [N228OddRowSupport.chainLayers,
      N228OddRowSupport.forward, Nat.add_zero]
  | succ n ih =>
      simp only [N228OddRowSupport.chainLayers, N228OddRowSupport.forward]
      rw [(cache_step first (by omega)).1]
      exact (ih (first + 1) (by omega)).trans (congrArg fCache (by omega))

private theorem forward_cache_valid (j : Nat) (hj : j ≤ width) :
    N228OddRowSupport.forward JointChargeSupport.source JointChargeSupport.target
      (N228OddRowSupport.chainLayers (JointChargeSupport.layer allowed) 0 j)
      (JointChargeSupport.startStates physicalStarts) = fCache j := by
  have h := forward_from_cache 0 j (by omega)
  rw [cache_boundary.1] at h
  simpa only [Nat.zero_add] using h

private theorem backward_from_cache (first n : Nat) (hn : first + n = width) :
    N228OddRowSupport.backward JointChargeSupport.source JointChargeSupport.target
      (N228OddRowSupport.chainLayers (JointChargeSupport.layer allowed) first n)
      (JointChargeSupport.endStates physicalEnds prescribedSourceCharge) =
      bCache first := by
  induction n generalizing first with
  | zero =>
      have he : first = width := by omega
      subst first
      simpa only [N228OddRowSupport.chainLayers, N228OddRowSupport.backward]
        using cache_boundary.2.symm
  | succ n ih =>
      simp only [N228OddRowSupport.chainLayers, N228OddRowSupport.backward]
      rw [ih (first + 1) (by omega)]
      exact (cache_step first (by omega)).2

private theorem backward_cache_valid (j : Nat) (hj : j ≤ width) :
    N228OddRowSupport.backward JointChargeSupport.source JointChargeSupport.target
      (N228OddRowSupport.chainLayers (JointChargeSupport.layer allowed) j (width - j))
      (JointChargeSupport.endStates physicalEnds prescribedSourceCharge) =
      bCache j :=
  backward_from_cache j (width - j) (by omega)

private def checkedRows (j : Nat) : List JointChargeSupport.Cell :=
  (JointChargeSupport.layer allowed j).filter fun cell => decide
    (JointChargeSupport.source cell ∈ fCache j ∧
      JointChargeSupport.target cell ∈ bCache (j + 1))

private def checkedValues (j : Nat) (k : Fin 8) : List Nat :=
  (checkedRows j).map fun cell => cell.physical.getD k.val 0

private theorem checkedValues_eq_supported (j : Nat) (hj : j < width) (k : Fin 8) :
    checkedValues j k = JointChargeSupport.supportedValues
      width prescribedSourceCharge allowed physicalStarts physicalEnds j k := by
  unfold checkedValues checkedRows JointChargeSupport.supportedValues
    N228OddRowSupport.supportedRows
  rw [forward_cache_valid j (by omega), backward_cache_valid (j + 1) (by omega)]

private def valueMask (values : List Nat) : Nat :=
  values.foldl (fun mask value => mask ||| (1 <<< value)) 0

private def fields : List (Fin 8) := [0,1,2,3,4,5,6,7]

private def checkedMasks : List (List Nat) :=
  (List.range width).map fun j =>
    fields.map fun k => valueMask (checkedValues j k)

private theorem checked_masks_verified : checkedMasks = expectedMasks := by
  decide +kernel

/-- Support masks computed by the imported original layered-path filter. -/
def supportedMasks : List (List Nat) :=
  (List.range width).map fun j => fields.map fun k => valueMask
    (JointChargeSupport.supportedValues width prescribedSourceCharge
      allowed physicalStarts physicalEnds j k)

/-- Full184-entry equality, with every internal transition recomputed in Lean. -/
theorem supported_masks_eq : supportedMasks = expectedMasks := by
  calc
    supportedMasks = checkedMasks := by
      unfold supportedMasks checkedMasks
      apply List.map_congr_left
      intro j hj
      apply List.map_congr_left
      intro k _hk
      rw [← checkedValues_eq_supported j (List.mem_range.mp hj) k]
    _ = expectedMasks := checked_masks_verified

def target8Values : List Nat := JointChargeSupport.supportedValues
  width prescribedSourceCharge allowed physicalStarts physicalEnds 8 (7 : Fin 8)

def target9Values : List Nat := JointChargeSupport.supportedValues
  width prescribedSourceCharge allowed physicalStarts physicalEnds 9 (7 : Fin 8)

private theorem target8_check :
    excludedTarget8.all (fun v => decide (v ∉ checkedValues 8 (7 : Fin 8))) = true := by
  decide +kernel

private theorem target9_check :
    excludedTarget9.all (fun v => decide (v ∉ checkedValues 9 (7 : Fin 8))) = true := by
  decide +kernel

/-- The eight removed odd values are absent from the exact joint support. -/
theorem target8_exclusions (v : Nat) (hv : v ∈ excludedTarget8) :
    v ∉ target8Values := by
  have h : v ∉ checkedValues 8 (7 : Fin 8) :=
    of_decide_eq_true (List.all_eq_true.mp target8_check v hv)
  unfold target8Values
  rw [← checkedValues_eq_supported 8 (by decide) (7 : Fin 8)]
  exact h

/-- Values1 and12 are absent from the exact second affected target field. -/
theorem target9_exclusions (v : Nat) (hv : v ∈ excludedTarget9) :
    v ∉ target9Values := by
  have h : v ∉ checkedValues 9 (7 : Fin 8) :=
    of_decide_eq_true (List.all_eq_true.mp target9_check v hv)
  unfold target9Values
  rw [← checkedValues_eq_supported 9 (by decide) (7 : Fin 8)]
  exact h

theorem target8_mask : (supportedMasks.getD 8 []).getD 7 0 = 480597 := by
  rw [supported_masks_eq]
  decide +kernel

theorem target9_mask : (supportedMasks.getD 9 []).getD 7 0 = 520189 := by
  rw [supported_masks_eq]
  decide +kernel

/-- The frozen source is exactly the original239-to0 clock-zero edge. -/
theorem source_scope_checked :
    width = 23 ∧ sourceRow = 239 ∧ targetRow = 0 ∧
    clock sourceRow = 0 ∧ advance sourceRow = 0 ∧
    (sourceRow + 1) % 240 = targetRow ∧
    phaseCharge (paritySign width) sourceRow % 11 =
      (prescribedSourceCharge : Int) := by decide +kernel

theorem input_shape_checked :
    inputMasks.length = 23 ∧ expectedMasks.length = 23 ∧
    inputMasks.all (fun row => decide (row.length = 8)) = true ∧
    expectedMasks.all (fun row => decide (row.length = 8)) = true ∧
    variableIds.length = 23 ∧ variableNames.length = 23 := by decide +kernel

theorem target_bindings_checked :
    (variableIds.getD 8 []).getD 7 0 = 8 ∧
    (variableNames.getD 8 []).getD 7 "" = "x_0_8" ∧
    (variableIds.getD 9 []).getD 7 0 = 9 ∧
    (variableNames.getD 9 []).getD 7 "" = "x_0_9" := by decide +kernel

#print axioms supported_masks_eq
#print axioms target8_exclusions
#print axioms target9_exclusions
#print axioms target8_mask
#print axioms target9_mask
#print axioms source_scope_checked
#print axioms input_shape_checked
#print axioms target_bindings_checked

end W20ScalarT240.Row239JointCertificate
