import CompactHeadFootprint
import CompactCutRotation
import Lean.PrivateName

/-! Transport the original zero-cut head restriction to every eighty-step
block. All states, ports and flags belong to one absolute-time compactRun.
This source makes no existence or infinite-compatibility claim. -/
namespace Rec0Rotation.CompactPeriodicHeadFootprint
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

macro "periodicHeadOriginalShift" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactCutRotation
    `Rec0Rotation.CompactCutRotation.compactRun_shift))

private theorem eighty_phase (j : Nat) : (80*j)%4 = 0 := by
  omega

private theorem eighty_coordinates (j t : Nat) :
    (80*j+t)%8 = t%8 ∧
      offset ((80*j+t)/8+1) = offset (t/8+1) := by
  have hd : (80*j+t)/8 = 10*j+t/8 := by omega
  constructor
  · omega
  · simp only [offset, hd]
    omega

private theorem donor_port_periodic (u j t : Nat) :
    donorPort u (80*j+t) = donorPort u t := by
  obtain ⟨hm, ho⟩ := eighty_coordinates j t
  simp only [donorPort, place, hm, ho]

private theorem donor_head_periodic (j t : Nat) :
    digitAt (run periodicDonor ((80*j+t)%8))
        (place ((80*j+t)/8+1) ((80*j+t)%8)) =
      digitAt (run periodicDonor (t%8)) (place (t/8+1) (t%8)) := by
  obtain ⟨hm, ho⟩ := eighty_coordinates j t
  simp only [place, hm, ho]

private theorem periodic_run (u j n : Nat) (C : List Nat) :
    compactRun u C (80*j+n) =
      let a := compactRun u C (80*j)
      let b := compactRun u a.1 n
      (b.1, a.2 && b.2) := by
  exact periodicHeadOriginalShift u u (80*j) n (eighty_phase j)
    (fun t _ => donor_port_periodic u j t) C n (Nat.le_refl n)

private theorem block_row (u j t : Nat) (C : List Nat) :
    (compactRun u (compactRun u C (80*j)).1 t).1 =
      (compactRun u C (80*j+t)).1 := by
  exact (congrArg (fun r : List Nat × Bool => r.1)
    (periodic_run u j t C)).symm

private theorem block_flag (u j n : Nat) (C : List Nat)
    (hf : (compactRun u C (80*j+n)).2 = true) :
    (compactRun u (compactRun u C (80*j)).1 n).2 = true := by
  have he := congrArg (fun r : List Nat × Bool => r.2)
    (periodic_run u j n C)
  have hboth :
      ((compactRun u C (80*j)).2 &&
        (compactRun u (compactRun u C (80*j)).1 n).2) = true :=
    he.symm.trans hf
  simp only [Bool.and_eq_true] at hboth
  exact hboth.2

private theorem same_row_bounds (u : Nat) (C : List Nat)
    (hb : Bounded C) (hs : C.reverse = C) (t : Nat) :
    Bounded (compactRun u C t).1 ∧
      ((compactRun u C t).1).reverse = (compactRun u C t).1 := by
  cases t with
  | zero => exact ⟨hb, hs⟩
  | succ t => exact CompactPositiveRows.compactRun_positive_rows u C t

private theorem block_length (u : Nat) (C : List Nat)
    (hC : 0 < C.length) (j : Nat) :
    (compactRun u C (80*j)).1.length = C.length := by
  have hp := eighty_phase j
  have hn : ¬ ((80*j)%4 = 1 ∨ (80*j)%4 = 2) := by omega
  have h := CompactDonorGeometry.compactRun_length_schedule u C hC (80*j)
  simpa only [if_neg hn] using h

private theorem eighty_decompose (n : Nat) :
    80*(n/80)+n%80 = n := by
  omega

/-- The original first-eighty footprint applies to every SAME-history
block. Its eighty-first flag is supplied at absolute time80*j+81.
The block's bounds, symmetry and width are derived from the initial row. -/
theorem compact_zero_block_head_footprint
    (C : List Nat) (hb : Bounded C) (hs : C.reverse = C)
    (hl : 4 ≤ C.length) (j : Nat)
    (hf : (compactRun 0 C (80*j+81)).2 = true) :
    ∀ t : Nat, t < 80 →
      digitAt (compactRun 0 C (80*j+t)).1 0 =
        digitAt (run periodicDonor ((80*j+t)%8))
          (place ((80*j+t)/8+1) ((80*j+t)%8)) ∨
      (t = 25 ∧ digitAt (compactRun 0 C (80*j+t)).1 0 = 6) ∨
      (t = 26 ∧ digitAt (compactRun 0 C (80*j+t)).1 0 = 12) ∨
      (t = 27 ∧ digitAt (compactRun 0 C (80*j+t)).1 0 = 9) ∨
      (t = 45 ∧ digitAt (compactRun 0 C (80*j+t)).1 0 = 9) := by
  have hrows := same_row_bounds 0 C hb hs (80*j)
  have hC : 0 < C.length :=
    Nat.lt_of_lt_of_le (by decide : 0 < 4) hl
  have hlen := block_length 0 C hC j
  have hwidth : 4 ≤ (compactRun 0 C (80*j)).1.length :=
    Nat.le_trans hl (Nat.le_of_eq hlen.symm)
  have hflags := block_flag 0 j 81 C hf
  have hlocal := CompactHeadFootprint.compact_zero_head_footprint
    (compactRun 0 C (80*j)).1 hrows.1 hrows.2 hwidth hflags
  intro t ht
  have h := hlocal t ht
  have he := block_row 0 j t C
  have hd := donor_head_periodic j t
  simpa only [he, ← hd] using h

/-- Conditional all-time schedule for one actual zero-cut trajectory.
Infinite compatibility is an explicit hypothesis; no finite certificate
is promoted to such a hypothesis by this theorem. -/
theorem compact_zero_all_time_head_footprint
    (C : List Nat) (hb : Bounded C) (hs : C.reverse = C)
    (hl : 4 ≤ C.length)
    (hf : ∀ N : Nat, (compactRun 0 C N).2 = true) :
    ∀ n : Nat,
      digitAt (compactRun 0 C n).1 0 =
        digitAt (run periodicDonor (n%8)) (place (n/8+1) (n%8)) ∨
      (n%80 = 25 ∧ digitAt (compactRun 0 C n).1 0 = 6) ∨
      (n%80 = 26 ∧ digitAt (compactRun 0 C n).1 0 = 12) ∨
      (n%80 = 27 ∧ digitAt (compactRun 0 C n).1 0 = 9) ∨
      (n%80 = 45 ∧ digitAt (compactRun 0 C n).1 0 = 9) := by
  intro n
  have h := compact_zero_block_head_footprint C hb hs hl (n/80)
    (hf (80*(n/80)+81)) (n%80) (Nat.mod_lt _ (by decide))
  simpa only [eighty_decompose n] using h

#print axioms compact_zero_block_head_footprint
#print axioms compact_zero_all_time_head_footprint
end Rec0Rotation.CompactPeriodicHeadFootprint
