import P196.OriginalMotifCertificate.NeutralMassBridge

/-!
Necessary residue filters for two supplied actual SAME-Frame entries.
The four physical premises are literal consumers of NeutralMassBridge.
Only its full digit-mass change and the existing orbit_mass_phase are reused.
The fixed two-copy/forty-clock specialization does not prove an occurrence
or a generic phase-cycle theorem. SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifCertificate.FrameResidueFilter

open Lychrel196 DecimalDigits DecimalMass
open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate.NeutralMassBridge
open P196.Direct196Overflow.NeutralMassClock
open P196.Direct196Overflow.Population (phase orbit_mass_phase)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Exact necessary residue for the SAME complete Frame at n and n+p. -/
theorem decimal196_frame_phase_residue
    (f : Frame) (d e : Nat → Nat) (L M n p k r : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + p)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + r)) :
    (phase n + r * f.motif.sum) % 9 = phase (n + p) := by
  have mass := (decimal196_frame_mass_change f d e L M n p k r
    hFirst hLast hFrameFirst hFrameLast).2
  calc
    (phase n + r * f.motif.sum) % 9 =
        (digitSum (orbit 196 n) + r * f.motif.sum) % 9 := by
      rw [← orbit_mass_phase n]
      simp only [Nat.add_mod, Nat.mod_mod]
    _ = digitSum (orbit 196 (n + p)) % 9 :=
      congrArg (fun x : Nat => x % 9) mass.symm
    _ = phase (n + p) := orbit_mass_phase (n + p)

/-- Neutrality of the inserted product suffices; the motif need not
itself have sum divisible by nine. -/
theorem decimal196_frame_neutral_product_clock
    (f : Frame) (d e : Nat → Nat) (L M n p k r : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + p)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + r))
    (hNeutral : 9 ∣ r * f.motif.sum) :
    p % 6 = 0 := by
  rcases hNeutral with ⟨K, hK⟩
  have mass := (decimal196_frame_mass_change f d e L M n p k r
    hFirst hLast hFrameFirst hFrameLast).2
  rw [hK] at mass
  exact decimal196_neutral_digit_mass_clock n p K mass

private theorem two_copy_forty_residue (n S : Nat)
    (h : (phase n + 2 * S) % 9 = phase (n + 40)) :
    (n % 2 = 0 ∧ S % 9 = 3) ∨ (n % 2 = 1 ∧ S % 9 = 6) := by
  have parity : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases parity with even | odd
  · left
    refine ⟨even, ?_⟩
    unfold phase at h
    repeat' first | split at h | omega
  · right
    refine ⟨odd, ?_⟩
    unfold phase at h
    repeat' first | split at h | omega

/-- A two-copy forty-step actual return forces residue three at even n
and residue six at odd n. Both entries keep the full caps and true center. -/
theorem decimal196_frame_two_copy_forty_residue
    (f : Frame) (d e : Nat → Nat) (L M n k : Nat)
    (hFirst : Canonical (orbit 196 n) d L)
    (hLast : Canonical (orbit 196 (n + 40)) e M)
    (hFrameFirst : foldPrefix L (columnSum d L) = f.word k)
    (hFrameLast : foldPrefix M (columnSum e M) = f.word (k + 2)) :
    (n % 2 = 0 ∧ f.motif.sum % 9 = 3) ∨
      (n % 2 = 1 ∧ f.motif.sum % 9 = 6) := by
  exact two_copy_forty_residue n f.motif.sum
    (decimal196_frame_phase_residue f d e L M n 40 k 2
      hFirst hLast hFrameFirst hFrameLast)

#print axioms decimal196_frame_phase_residue
#print axioms decimal196_frame_neutral_product_clock
#print axioms decimal196_frame_two_copy_forty_residue

end P196.OriginalMotifCertificate.FrameResidueFilter
