import P196.Boundaries.Scalar240.Charges.Charge
import P196.DigitCarry.Charges.FoldedWordsMod11.Words
import P196.Periodic.AffineReturns.EvenPeriodReset.Core

/-! Concrete W20 recurrence bound to the shared even-period scalar reset. -/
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

private def phaseAlpha (t : Nat) : Int :=
  if clock t = 0 then 2 else 0

private def phaseDelta (sigma : Int) (t : Nat) : Int :=
  if clock t = 0 then
    (leftLow t (cut t) : Int) + (leftHigh t (cut t) : Int) -
      2 * sigma * (scalarCarry t : Int)
  else resetCharge sigma t

private def phaseRecurrenceB : Bool :=
  (List.range 240).all fun t =>
    decide (phaseCharge 1 ((t + 1) % 240) % 11 =
      (phaseAlpha t * (phaseCharge 1 t % 11) + phaseDelta 1 t) % 11) &&
    decide (phaseCharge (-1) ((t + 1) % 240) % 11 =
      (phaseAlpha t * (phaseCharge (-1) t % 11) + phaseDelta (-1) t) % 11)

private theorem phase_recurrence_verified : phaseRecurrenceB = true := by decide

/-- The original physical recurrence is an instance of the shared scalar reset. -/
theorem caps_phase_charge (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) (t : Nat) (ht : t < 240) :
    alternatingSum (rows.getD t []) % 11 =
      phaseCharge (paritySign width) t % 11 := by
  have hedge (j : Nat) (hj : j < 240) :
      edgeB width j (rows.getD j []) (rows.getD ((j+1)%240) []) = true := by
    have hc := h
    simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact List.all_eq_true.mp hc.2 j (List.mem_range.mpr hj)
  have zero_even (j : Nat) (_hj : j < 240) (he : j % 2 = 0) :
      phaseAlpha j = 0 := by
    simp [phaseAlpha, clock, he]
  have rho_edge (j : Nat) (hj : j < 240) :
      phaseCharge (paritySign width) ((j + 1) % 240) % 11 =
        (phaseAlpha j * (phaseCharge (paritySign width) j % 11) +
          phaseDelta (paritySign width) j) % 11 := by
    have hc := List.all_eq_true.mp phase_recurrence_verified j
      (List.mem_range.mpr hj)
    have hd :
        phaseCharge 1 ((j + 1) % 240) % 11 =
          (phaseAlpha j * (phaseCharge 1 j % 11) + phaseDelta 1 j) % 11 ∧
        phaseCharge (-1) ((j + 1) % 240) % 11 =
          (phaseAlpha j * (phaseCharge (-1) j % 11) + phaseDelta (-1) j) % 11 := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc
    rcases paritySign_cases width with hs | hs
    · simpa only [hs] using hd.1
    · simpa only [hs] using hd.2
  have x_edge (j : Nat) (hj : j < 240) :
      alternatingSum (rows.getD ((j + 1) % 240) []) % 11 =
        (phaseAlpha j * (alternatingSum (rows.getD j []) % 11) +
          phaseDelta (paritySign width) j) % 11 := by
    have he := edge_charge_mod11 width j (rows.getD j [])
      (rows.getD ((j + 1) % 240) []) (hedge j hj)
    by_cases hg : clock j = 0
    · simp only [phaseAlpha, phaseDelta, hg, ite_true] at he ⊢
      omega
    · simpa only [phaseAlpha, phaseDelta, hg, ite_false,
        Int.zero_mul, Int.zero_add] using he
  exact EvenPeriodAffineReset.scalar_reset 240 (by decide) (by decide)
    phaseAlpha (phaseDelta (paritySign width))
    (fun j => phaseCharge (paritySign width) j % 11)
    (fun j => alternatingSum (rows.getD j []))
    zero_even rho_edge x_edge t ht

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
