import P196.W20ScalarT240.Charge
import P196.PaperMod11.Words

/-! Concrete two-edge consequences for the original independent 240 rows. -/
namespace W20ScalarT240
open Agent2Exterior
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def phaseCharge (sigma : Int) (t : Nat) : Int :=
  let p := (t + 239) % 240
  if t % 2 = 1 then resetCharge sigma p
  else
    2 * resetCharge sigma ((p + 239) % 240) +
      (leftLow p (cut p) : Int) + (leftHigh p (cut p) : Int) -
      2 * sigma * (scalarCarry p : Int)

/-- Each row uses its preceding one or two original physical edges. -/
theorem caps_phase_charge (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240) :
    alternatingSum (rows.getD t []) % 11 =
      phaseCharge (paritySign width) t % 11 := by
  have hedge (j : Nat) (hj : j < 240) :
      edgeB width j (rows.getD j []) (rows.getD ((j+1)%240) []) = true := by
    have hc := h
    simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact List.all_eq_true.mp hc.2 j (List.mem_range.mpr hj)
  let p := (t + 239) % 240
  have hp : p < 240 := Nat.mod_lt _ (by decide)
  have hpn : (p + 1) % 240 = t := by dsimp [p]; omega
  by_cases ho : t % 2 = 1
  · have hpc : clock p = 1 := by
      have he : p % 2 = 0 := by dsimp [p]; omega
      simp only [clock, he, if_pos rfl]
    have he := edge_charge_clock_one width p (rows.getD p [])
      (rows.getD ((p+1)%240) []) (hedge p hp) hpc
    rw [hpn] at he
    simpa only [phaseCharge, ho, if_pos rfl] using he
  · have hpc : clock p = 0 := by
      have he : p % 2 ≠ 0 := by dsimp [p]; omega
      simp only [clock, if_neg he]
    let q := (p + 239) % 240
    have hq : q < 240 := Nat.mod_lt _ (by decide)
    have hqn : (q+1)%240 = p := by dsimp [q]; omega
    have hqc : clock q = 1 := by
      have he : q % 2 = 0 := by dsimp [q, p]; omega
      simp only [clock, he, if_pos rfl]
    have he0 := edge_charge_clock_zero width p (rows.getD p [])
      (rows.getD ((p+1)%240) []) (hedge p hp) hpc
    have he1 := edge_charge_clock_one width q (rows.getD q [])
      (rows.getD ((q+1)%240) []) (hedge q hq) hqc
    rw [hpn] at he0
    rw [hqn] at he1
    simp only [phaseCharge, ho, ite_false]
    change alternatingSum (rows.getD t []) % 11 =
      (2 * resetCharge (paritySign width) q +
       (leftLow p (cut p) : Int) + (leftHigh p (cut p) : Int) -
       2 * paritySign width * (scalarCarry p : Int)) % 11
    omega

theorem phase_charge_root :
    phaseCharge 1 0 % 11 = 9 ∧ phaseCharge (-1) 0 % 11 = 6 := by decide

theorem caps_root_charge_even (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (hw : width % 2 = 0) :
    alternatingSum (rows.getD 0 []) % 11 = 9 := by
  have he := caps_phase_charge width rows h 0 (by decide)
  have hs : paritySign width = 1 := by
    rw [PaperMod11.paritySign_mod, if_pos hw]
  rw [hs] at he
  exact he.trans phase_charge_root.1

theorem caps_root_charge_odd (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (hw : width % 2 = 1) :
    alternatingSum (rows.getD 0 []) % 11 = 6 := by
  have he := caps_phase_charge width rows h 0 (by decide)
  have hs : paritySign width = -1 := by
    rw [PaperMod11.paritySign_mod, if_neg (by omega)]
  rw [hs] at he
  exact he.trans phase_charge_root.2

def evenWidthCharges : List Nat := [9,0,0,1,2,9,7,7,3,7,1,8,6,6,0,6,10,6,3,8,3,9,5,5,1,8,3,1,1,8,6,5,9,4,8,3,7,7,3,10,9,0,0,10,8,9,6,1,4,10,8,1,1,2,5,5,8,0,9,6,2,5,9,7,1,4,8,1,2,9,6,6,3,10,9,1,1,10,10,4,6,3,6,4,10,3,4,10,9,10,9,2,3,9,6,9,7,0,0,0,9,1,2,10,9,0,9,4,9,2,3,8,4,7,5,8,4,10,9,2,6,5,8,2,3,1,3,6,1,2,3,4,9,7,2,8,3,3,6,0,10,8,4,10,9,9,5,4,8,1,3,0,0,2,4,4,9,4,7,7,1,6,3,9,7,6,10,2,6,4,6,5,9,1,3,3,4,3,6,3,6,6,10,2,4,3,6,9,6,5,9,0,1,1,2,0,10,2,6,7,3,8,3,5,0,6,0,9,7,5,0,9,6,10,8,0,0,8,3,3,5,0,1,4,6,1,0,7,5,6,0,3,6,5,1,9,6,7,2,10]
def oddWidthCharges : List Nat := [6,5,3,0,4,2,4,1,6,6,3,1,3,0,3,5,1,10,0,2,6,8,7,9,9,2,6,0,3,1,3,10,1,3,10,7,4,1,6,9,0,4,8,4,0,8,8,5,1,4,0,0,3,6,2,10,0,10,0,10,10,10,1,6,3,8,5,6,5,8,8,10,0,4,1,0,3,3,7,9,9,2,8,8,7,8,7,9,0,3,6,7,6,8,8,2,4,5,3,10,0,5,10,4,1,10,0,8,6,7,6,7,6,0,2,2,7,9,0,6,3,10,0,1,5,5,0,0,4,1,5,8,6,1,5,7,5,7,3,5,2,7,6,3,6,3,8,3,10,5,0,5,3,1,6,8,6,9,10,6,3,10,0,3,10,5,1,6,3,9,9,4,0,5,0,8,7,2,8,7,3,0,2,1,6,7,3,3,9,4,0,4,9,6,5,10,1,6,3,1,6,7,5,9,8,0,3,8,9,9,8,3,9,9,10,4,8,2,6,2,7,4,9,9,9,0,2,0,2,0,3,2,8,9,9,3,9,6,4,3]

def phaseChargeTableB : Bool :=
  (List.range 240).all fun t =>
    decide (phaseCharge 1 t % 11 = (evenWidthCharges.getD t 0 : Int)) &&
    decide (phaseCharge (-1) t % 11 = (oddWidthCharges.getD t 0 : Int))

theorem phase_charge_table_verified : phaseChargeTableB = true := by decide

/-- Machine-readable table cut for each original independent row. -/
theorem caps_phase_charge_table (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240) :
    alternatingSum (rows.getD t []) % 11 =
      ((if width % 2 = 0 then evenWidthCharges else oddWidthCharges).getD t 0 : Int) := by
  have he := caps_phase_charge width rows h t ht
  have hc := List.all_eq_true.mp phase_charge_table_verified t (List.mem_range.mpr ht)
  have hd :
      phaseCharge 1 t % 11 = (evenWidthCharges.getD t 0 : Int) ∧
      phaseCharge (-1) t % 11 = (oddWidthCharges.getD t 0 : Int) := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc
  by_cases hw : width % 2 = 0
  · rw [PaperMod11.paritySign_mod, if_pos hw] at he
    rw [if_pos hw]
    exact he.trans hd.1
  · rw [PaperMod11.paritySign_mod, if_neg hw] at he
    rw [if_neg hw]
    exact he.trans hd.2

#print axioms caps_phase_charge
#print axioms phase_charge_root
#print axioms caps_root_charge_even
#print axioms caps_root_charge_odd
#print axioms phase_charge_table_verified
#print axioms caps_phase_charge_table
end W20ScalarT240
