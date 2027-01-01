import P196.OriginalMotifGainResidue
import P196.OriginalMotifWidthBudget
import P196.OriginalMotifPositiveMass

/-!
A finite actual-entry motif dynamics supplies an exact six-clock recurrence
after shifting to a repeated phase and taking three laps. The original
MotifEdge, complete frames, caps, ports, and true centers are unchanged.
This does not prove that every original single lap has gain divisible by
three. The non-six branch instead has an exact three-lap mass-residue clock.

The private state_offset adapter below is literal accepted ff5a64 reuse.
The finite collision invokes the accepted fin_injective_le theorem.
No arithmetic grid, native evaluation, certificate witness, or new carry
transducer is introduced. SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifSixClockRecurrence

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotif196PeriodBound P196.OriginalMotifStateCount
open P196.OriginalMotifGainResidue P196.OriginalMotifWidthBudget
open P196.OriginalArithmeticGuard (V)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem state_offset {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat) :
    certificateState C i k t =
      ((certificateState C i 0 t).1, (certificateState C i 0 t).2 + k) := by
  induction t with
  | zero => simp only [certificateState, Nat.zero_add]
  | succ t ih =>
    have hs := congrArg
      (fun s : Fin p × Nat =>
        (C.next s.1, s.2 + (C.edge s.1).added)) ih
    calc
      certificateState C i k (t + 1) =
          (C.next (certificateState C i 0 t).1,
            ((certificateState C i 0 t).2 + k) +
              (C.edge (certificateState C i 0 t).1).added) := hs
      _ = ((certificateState C i 0 (t + 1)).1,
          (certificateState C i 0 (t + 1)).2 + k) := by
        apply Prod.ext
        · rfl
        · change ((certificateState C i 0 t).2 + k) +
              (C.edge (certificateState C i 0 t).1).added =
            ((certificateState C i 0 t).2 +
              (C.edge (certificateState C i 0 t).1).added) + k
          omega

private theorem finite_phase_repeat {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k : Nat) :
    ∃ a b : Nat, a < b ∧ b ≤ p ∧
      (certificateState C i k b).1 = (certificateState C i k a).1 := by
  have hcollision : ∃ a b : Fin (p + 1), a ≠ b ∧
      (certificateState C i k a.val).1 =
        (certificateState C i k b.val).1 := by
    apply Classical.byContradiction
    intro hn
    have hi : ∀ a b : Fin (p + 1),
        (certificateState C i k a.val).1 =
          (certificateState C i k b.val).1 → a = b := by
      intro a b he
      apply Classical.byContradiction
      intro hne
      exact hn ⟨a, b, hne, he⟩
    have hbound := fin_injective_le (p + 1) p
      (fun a => (certificateState C i k a.val).1) hi
    omega
  obtain ⟨a, b, hne, he⟩ := hcollision
  have hv : a.val ≠ b.val := by
    intro h
    exact hne (Fin.ext h)
  have ha := a.isLt
  have hb := b.isLt
  by_cases hab : a.val < b.val
  · exact ⟨a.val, b.val, hab, by omega, he.symm⟩
  · exact ⟨b.val, a.val, by omega, by omega, he⟩

/-- A positive returned phase has positive actual copy gain.
The existing terminal-width budget supplies this conclusion even without
numeric196 entry. No additional terminal or cap assumption is introduced. -/
theorem positive_phase_copy_gain {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i k t).1 = i) :
    0 < (certificateState C i 0 t).2 := by
  have hz : (certificateState C i 0 t).1 = i := by
    rw [state_offset] at hphase
    exact hphase
  have htwo : (certificateState C i 2 t).1 = i := by
    rw [state_offset]
    exact hz
  let x : Nat → Nat := fun j =>
    (terminalExtra (C.edge (certificateState C i 2 j).1).finish
      (C.frame (certificateState C i 2 j).1).center).toList.length
  have hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length :=
    fun _ _ => rfl
  have hp := (motif_phase_terminal_frequency C i t ht htwo x hx).1
  have hb := phase_cycle_terminal_gain C i 2 t htwo x hx
  apply Nat.pos_of_ne_zero
  intro hzero
  rw [hzero, Nat.mul_zero] at hb
  omega

/-- Three traversals preserve the same full frame and numeric orbit.
The normalized gain is the actual accumulated edge gain, not a new premise.
Divisibility is asserted for the normalized period, not the original lap. -/
theorem actual196_three_lap_return {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k n t : Nat)
    (hactual : V ((C.frame i).word k) = Lychrel196.orbit 196 n)
    (hphase : (certificateState C i k t).1 = i) :
    certificateState C i k (t * 3) =
      (i, k + (certificateState C i 0 t).2 * 3) ∧
    (certificateState C i 0 (t * 3)).2 =
      (certificateState C i 0 t).2 * 3 ∧
    (certificateState C i 0 (t * 3)).2 % 3 = 0 ∧
    (t * 3) % 6 = 0 ∧
    V ((C.frame i).word (k + (certificateState C i 0 t).2 * 3)) =
      Lychrel196.orbit 196 (n + t * 3) := by
  have hs := motif_phase_cycle_states C i k t hphase 3
  have hz : (certificateState C i 0 t).1 = i := by
    rw [state_offset] at hphase
    exact hphase
  have hzs := motif_phase_cycle_states C i 0 t hz 3
  have hg : (certificateState C i 0 (t * 3)).2 =
      (certificateState C i 0 t).2 * 3 := by
    have h := congrArg (fun s : Fin p × Nat => s.2) hzs
    change (certificateState C i 0 (t * 3)).2 =
      0 + (certificateState C i 0 t).2 * 3 at h
    simpa only [Nat.zero_add] using h
  have hdiv : (certificateState C i 0 (t * 3)).2 % 3 = 0 := by
    rw [hg]
    omega
  have hreturn : (certificateState C i k (t * 3)).1 = i := by
    rw [hs]
  have hsix := actual196_motif_cycle_six_of_gain_three
    C i k n (t * 3) hactual hreturn hdiv
  have hv := motif_state_value C i k (t * 3)
  rw [hs] at hv
  change V ((C.frame i).word (k + (certificateState C i 0 t).2 * 3)) =
    Lychrel196.orbit (V ((C.frame i).word k)) (t * 3) at hv
  rw [hactual, ← LychrelCertificates.orbit_add] at hv
  exact ⟨hs, hg, hdiv, hsix, hv⟩

/-- In the residual non-six branch, the accumulated gain-times-mass residue
returns exactly at multiples of three laps. This classifies the necessary
clock; it is not a full-cap witness for that branch. -/
theorem actual196_non_six_mass_clock {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k n t : Nat)
    (hactual : V ((C.frame i).word k) = Lychrel196.orbit 196 n)
    (hphase : (certificateState C i k t).1 = i)
    (hnonsix : t % 6 ≠ 0) (r : Nat) :
    ((certificateState C i 0 (t * r)).2 *
      (C.frame i).motif.sum) % 9 = 0 ↔ r % 3 = 0 := by
  let G := (certificateState C i 0 t).2
  let m := (C.frame i).motif.sum
  have hn := actual196_motif_cycle_non_six C i k n t
    hactual hphase hnonsix
  have hnonzero : (G * m) % 9 ≠ 0 := by
    intro h
    exact hnonsix ((actual196_motif_cycle_six_iff_gain_mass
      C i k n t hactual hphase).mpr h)
  have hx : (G * m) % 9 = 3 ∨ (G * m) % 9 = 6 := by
    have hm : m % 9 = 3 ∨ m % 9 = 6 := hn.1
    have hmod : (G * m) % 9 = ((G % 9) * (m % 9)) % 9 :=
      Nat.mul_mod G m 9
    rcases hm with h3 | h6
    · rw [h3] at hmod
      omega
    · rw [h6] at hmod
      omega
  have hz : (certificateState C i 0 t).1 = i := by
    rw [state_offset] at hphase
    exact hphase
  have hs := motif_phase_cycle_states C i 0 t hz r
  simp only [Nat.zero_add] at hs
  rw [hs]
  change ((G * r) * m) % 9 = 0 ↔ r % 3 = 0
  rw [Nat.mul_right_comm G r m, Nat.mul_mod]
  have hrel := Nat.mod_mod_of_dvd r (by decide : 3 ∣ 9)
  rcases hx with h3 | h6
  · rw [h3]
    omega
  · rw [h6]
    omega

/-- Every finite exact dynamics with an actual196 numeric entry supplies a
six-divisible positive recurrence after a shift a<p, with period at most
3*p and positive three-divisible actual copy gain. All repetitions use the
SAME supplied original dynamics and the SAME numeric orbit.
No original single-lap six-divisibility or certificate existence is claimed. -/
theorem actual196_bounded_six_clock_recurrence {p : Nat}
    (C : MotifDynamics p) (i : Fin p) (k n : Nat)
    (hactual : V ((C.frame i).word k) = Lychrel196.orbit 196 n) :
    ∃ (a t G : Nat) (j : Fin p) (K : Nat),
      a < p ∧ 0 < t ∧ t ≤ 3 * p ∧ t % 6 = 0 ∧
      0 < G ∧ G % 3 = 0 ∧
      certificateState C i k a = (j, K) ∧
      (certificateState C j 0 t).2 = G ∧
      0 < (C.frame j).motif.sum ∧
      V ((C.frame j).word K) = Lychrel196.orbit 196 (n + a) ∧
      ∀ r : Nat,
        certificateState C i k (a + t * r) = (j, K + G * r) ∧
        V ((C.frame j).word (K + G * r)) =
          Lychrel196.orbit 196 (n + a + t * r) := by
  obtain ⟨a, b, hab, hbp, he⟩ := finite_phase_repeat C i k
  let s := certificateState C i k a
  let u := b - a
  have hu : 0 < u := by dsimp only [u]; omega
  have hup : u ≤ p := by dsimp only [u]; omega
  have hsum : a + u = b := by dsimp only [u]; omega
  have hs := motif_state_add C i k a u
  rw [hsum] at hs
  have hp : (certificateState C s.1 s.2 u).1 = s.1 := by
    exact (congrArg (fun z : Fin p × Nat => z.1) hs).symm.trans he
  have hentry : V ((C.frame s.1).word s.2) =
      Lychrel196.orbit 196 (n + a) := by
    dsimp only [s]
    rw [motif_state_value, hactual, ← LychrelCertificates.orbit_add]
  have hnorm := actual196_three_lap_return C s.1 s.2 (n + a) u hentry hp
  let G := (certificateState C s.1 0 u).2 * 3
  have hG : 0 < G :=
    Nat.mul_pos (positive_phase_copy_gain C s.1 s.2 u hu hp) (by decide)
  have hGdiv : G % 3 = 0 := by dsimp only [G]; omega
  have htphase : (certificateState C s.1 s.2 (u * 3)).1 = s.1 := by
    rw [hnorm.1]
  have hm := P196.OriginalMotifPositiveMass.actual196_attached_motif_mass_pos
    C s.1 s.2 (n + a) hentry
  refine ⟨a, u * 3, G, s.1, s.2, by omega, by omega, by omega,
    hnorm.2.2.2.1, hG, hGdiv, rfl, hnorm.2.1, hm, hentry, ?_⟩
  intro r
  have hcycle := motif_phase_cycle_states C s.1 s.2 (u * 3) htphase r
  rw [hnorm.2.1] at hcycle
  change certificateState C s.1 s.2 (u * 3 * r) =
    (s.1, s.2 + G * r) at hcycle
  have hwhole := motif_state_add C i k a (u * 3 * r)
  change certificateState C i k (a + u * 3 * r) =
    certificateState C s.1 s.2 (u * 3 * r) at hwhole
  have hv := motif_state_value C s.1 s.2 (u * 3 * r)
  rw [hcycle] at hv
  change V ((C.frame s.1).word (s.2 + G * r)) =
    Lychrel196.orbit (V ((C.frame s.1).word s.2)) (u * 3 * r) at hv
  rw [hentry, ← LychrelCertificates.orbit_add] at hv
  exact ⟨hwhole.trans hcycle, hv⟩

#print axioms P196.OriginalMotifSixClockRecurrence.positive_phase_copy_gain
#print axioms P196.OriginalMotifSixClockRecurrence.actual196_three_lap_return
#print axioms P196.OriginalMotifSixClockRecurrence.actual196_non_six_mass_clock
#print axioms P196.OriginalMotifSixClockRecurrence.actual196_bounded_six_clock_recurrence

end P196.OriginalMotifSixClockRecurrence
