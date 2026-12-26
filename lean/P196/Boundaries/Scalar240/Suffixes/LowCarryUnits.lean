import P196.Boundaries.Scalar240.SavedCandidates.SavedFiveCarry

/-!
Optional next-epoch negative units for the three already verified phase49
low carries. The retained native mapping is pinned outside this module:
CSP17739 -> [64595], CSP19659 -> [66155], CSP21579 -> [67713].
Each source field has domain {0,1} and a one-bit positive mapping.

This module keeps both semantic agreements explicit. It does not establish
the original CNF serializer, its allocator, or any native solver result.
Source-only draft: compilation, replay, and axiom audit remain pending.
-/
namespace W20ScalarT240.LowCarryUnits
open JointChargeSupport PrefixWindow45.SavedFiveCarry

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- (Original CSP field ID, positive DIMACS variable ID). -/
def retainedBitBindings : List (Nat × Nat) :=
  [(17739,64595), (19659,66155), (21579,67713)]

def bitValue (sat : Nat → Bool) (v : Nat) : Nat :=
  if sat v then 1 else 0

/-- Only the three retained one-bit correspondences are assumed.
The existing LowAssignmentAgrees premise separately binds CSP fields to
the actual original cap rows. -/
def OriginalBitAssignmentAgrees
    (original : Nat → Nat) (sat : Nat → Bool) : Prop :=
  ∀ p ∈ retainedBitBindings, original p.1 = bitValue sat p.2

/-- A negative unit is satisfied exactly when its positive variable is false. -/
def negativeUnitVariables : List Nat :=
  retainedBitBindings.map Prod.snd

def payloadB (sat : Nat → Bool) : Bool :=
  negativeUnitVariables.all (fun v => !(sat v))

private theorem false_of_bitValue_zero (sat : Nat → Bool) (v : Nat)
    (h : bitValue sat v = 0) : sat v = false := by
  cases hbit : sat v with
  | false => rfl
  | true => simp [bitValue, hbit] at h

/-- All three actual carry-zero theorems force the corresponding retained
native bits to false under the two explicit assignment agreements. -/
theorem caps_unit_bits_false
    (rows : List (List Nat)) (hc : capsB 23 rows = true)
    (original : Nat → Nat) (hLow : LowAssignmentAgrees rows original)
    (sat : Nat → Bool) (hBits : OriginalBitAssignmentAgrees original sat) :
    sat 64595 = false ∧ sat 66155 = false ∧ sat 67713 = false := by
  have h49 : original 17739 = 0 := by
    have ha := hLow 49 (by decide) 3 (by decide)
    change original 17739 = lowCarry 49 (rows.getD 49 []) 3 at ha
    have hz := caps_phase49_lowCarry_zero 23 rows hc 0 (Or.inl rfl)
    exact ha.trans (by simpa using hz)
  have h129 : original 19659 = 0 := by
    have ha := hLow 129 (by decide) 3 (by decide)
    change original 19659 = lowCarry 129 (rows.getD 129 []) 3 at ha
    have hz := caps_phase49_lowCarry_zero 23 rows hc 80 (Or.inr (Or.inl rfl))
    exact ha.trans (by simpa using hz)
  have h209 : original 21579 = 0 := by
    have ha := hLow 209 (by decide) 3 (by decide)
    change original 21579 = lowCarry 209 (rows.getD 209 []) 3 at ha
    have hz := caps_phase49_lowCarry_zero 23 rows hc 160 (Or.inr (Or.inr rfl))
    exact ha.trans (by simpa using hz)
  have hb49 : original 17739 = bitValue sat 64595 :=
    hBits (17739,64595) (by simp [retainedBitBindings])
  have hb129 : original 19659 = bitValue sat 66155 :=
    hBits (19659,66155) (by simp [retainedBitBindings])
  have hb209 : original 21579 = bitValue sat 67713 :=
    hBits (21579,67713) (by simp [retainedBitBindings])
  exact ⟨false_of_bitValue_zero sat 64595 (hb49.symm.trans h49),
    false_of_bitValue_zero sat 66155 (hb129.symm.trans h129),
    false_of_bitValue_zero sat 67713 (hb209.symm.trans h209)⟩

/-- Boolean satisfaction of exactly the three negative units.
No additional coefficient or phase50 restriction is present. -/
theorem caps_unit_payloadB
    (rows : List (List Nat)) (hc : capsB 23 rows = true)
    (original : Nat → Nat) (hLow : LowAssignmentAgrees rows original)
    (sat : Nat → Bool) (hBits : OriginalBitAssignmentAgrees original sat) :
    payloadB sat = true := by
  obtain ⟨h0,h1,h2⟩ := caps_unit_bits_false rows hc original hLow sat hBits
  simp [payloadB, negativeUnitVariables, retainedBitBindings, h0, h1, h2]

#print axioms caps_unit_bits_false
#print axioms caps_unit_payloadB
end W20ScalarT240.LowCarryUnits
