import P196.OriginalMotifCarryCoefficient
import P196.OriginalMotifZeroDefectCommutation
import P196.OriginalMotifCentralCarryProbe

/-!
Zero central defect is preserved by every complete original edge with a
nonempty motif. The full carry correction vanishes for a structural reason:
the complete central word commutes with the motif, so its carry trace has
only the squared geometric scale. The finite path consequence rules out
opposite-sign carry-probe cancellation in this sector.
SOURCE_ONLY_UNCOMPILED; all three new dependencies require native admission.
-/
namespace P196.OriginalMotifZeroDefectTransport

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifCarryCoefficient
open P196.OriginalMotifZeroDefectCommutation
open P196.OriginalMotifCentralCarryProbe
open P196.OriginalMotifCycleBudget (edge_motif_length)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The exact local zero-defect sector has a zero full carry probe.
No individual carry bit is asserted to vanish. -/
theorem motif_edge_zero_carry_probe {a b : Frame} (e : MotifEdge a b)
    (hz : centralDefect a = 0) :
    quadraticProbe ((10 : Int) ^ a.motif.length)
      (reflectedCarryValue a) = 0 := by
  have hc := (motif_edge_zero_defect_iff_commutation e).mp hz
  have hn := central_commutation_carry_probe e hc
  dsimp only at hn
  have hi := congrArg Int.ofNat hn
  simp only [Int.ofNat_add, Int.ofNat_mul, Int.ofNat_eq_coe, Int.natCast_pow] at hi
  let T : Int := 10 ^ a.motif.length
  change reflectedCarryValue a 2 + (T * T) * reflectedCarryValue a 0 =
    (T * T + 1) * reflectedCarryValue a 1 at hi
  change (T * T + 1) * reflectedCarryValue a 1 -
    reflectedCarryValue a 2 - T * T * reflectedCarryValue a 0 = 0
  omega

/-- The nonempty original motif makes every scale in the exact transport
nonzero. Consequently zero defect passes to the actual target Frame. -/
theorem motif_edge_zero_defect {a b : Frame} (e : MotifEdge a b)
    (hne : a.motif ≠ []) (hz : centralDefect a = 0) :
    centralDefect b = 0 := by
  let T : Int := 10 ^ a.motif.length
  have ht : 1 < T := by
    cases hm : a.motif.length with
    | zero =>
        have hempty : a.motif = [] := List.length_eq_zero_iff.mp hm
        exact False.elim (hne hempty)
    | succ n =>
        have hp : (0 : Int) < 10 ^ n := Int.pow_pos (by decide)
        change 1 < (10 : Int) ^ a.motif.length
        rw [hm, Int.pow_succ]
        omega
  have hp := motif_edge_zero_carry_probe e hz
  have h := motif_edge_middle_transport e
  dsimp only at h
  rw [hp, hz] at h
  simp only [Int.mul_zero, Int.zero_mul, Int.add_zero] at h
  have hscale :
      0 < (10 : Int) ^ b.left.length * T ^ (e.added + 1) *
        T * ((T - 1) * (T - 1)) := by
    apply Int.mul_pos
    · apply Int.mul_pos
      · exact Int.mul_pos (Int.pow_pos (by decide))
          (Int.pow_pos (by omega))
      · omega
    · exact Int.mul_pos (by omega) (by omega)
  have hproduct : centralDefect b *
      ((10 : Int) ^ b.left.length * T ^ (e.added + 1) *
        T * ((T - 1) * (T - 1))) = 0 := by
    simpa only [T, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  exact (Int.mul_eq_zero.mp hproduct).resolve_right (Int.ne_of_gt hscale)

/-- Along any supplied finite original edge path, a zero-defect initial
Frame remains zero-defect and every full carry probe is individually zero.
A returned path therefore needs no cancellation between positive and
negative probes in this sector. No path existence is assumed or produced. -/
theorem zero_defect_path
    (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hne : (f 0).motif ≠ []) (hz : centralDefect (f 0) = 0) :
    (∀ r, r ≤ p → centralDefect (f r) = 0) ∧
      ∀ j, j < p →
        quadraticProbe ((10 : Int) ^ (f j).motif.length)
          (reflectedCarryValue (f j)) = 0 := by
  have hall : ∀ r, r ≤ p →
      (f r).motif.length = (f 0).motif.length ∧
        centralDefect (f r) = 0 := by
    intro r
    induction r with
    | zero => intro _; exact ⟨rfl, hz⟩
    | succ r ih =>
        intro hr
        obtain ⟨hl, hzprev⟩ := ih (by omega)
        have hj : r < p := by omega
        have he := e r hj
        have hn : (f r).motif ≠ [] := by
          intro hempty
          have hpos := List.length_pos_iff.mpr hne
          rw [hempty, List.length_nil] at hl
          omega
        exact ⟨(edge_motif_length he).trans hl,
          motif_edge_zero_defect he hn hzprev⟩
  constructor
  · intro r hr
    exact (hall r hr).2
  · intro j hj
    exact motif_edge_zero_carry_probe (e j hj) (hall j (by omega)).2

#print axioms P196.OriginalMotifZeroDefectTransport.motif_edge_zero_carry_probe
#print axioms P196.OriginalMotifZeroDefectTransport.motif_edge_zero_defect
#print axioms P196.OriginalMotifZeroDefectTransport.zero_defect_path

end P196.OriginalMotifZeroDefectTransport
