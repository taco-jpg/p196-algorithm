import P196.OriginalMotifSixClockRecurrence

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotif196PeriodBound P196.OriginalMotifStateCount
open P196.OriginalMotifGainResidue P196.OriginalMotifWidthBudget
open P196.OriginalArithmeticGuard (V)

set_option autoImplicit false
set_option Elab.async false

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i k t).1 = i),
    0 < (certificateState C i 0 t).2 :=
  P196.OriginalMotifSixClockRecurrence.positive_phase_copy_gain

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k n t : Nat)
    (hactual : V ((C.frame i).word k) = Lychrel196.orbit 196 n)
    (hphase : (certificateState C i k t).1 = i),
    certificateState C i k (t * 3) =
      (i, k + (certificateState C i 0 t).2 * 3) ∧
    (certificateState C i 0 (t * 3)).2 =
      (certificateState C i 0 t).2 * 3 ∧
    (certificateState C i 0 (t * 3)).2 % 3 = 0 ∧
    (t * 3) % 6 = 0 ∧
    V ((C.frame i).word (k + (certificateState C i 0 t).2 * 3)) =
      Lychrel196.orbit 196 (n + t * 3) :=
  P196.OriginalMotifSixClockRecurrence.actual196_three_lap_return

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k n t : Nat)
    (hactual : V ((C.frame i).word k) = Lychrel196.orbit 196 n)
    (hphase : (certificateState C i k t).1 = i)
    (hnonsix : t % 6 ≠ 0) (r : Nat),
    ((certificateState C i 0 (t * r)).2 *
      (C.frame i).motif.sum) % 9 = 0 ↔ r % 3 = 0 :=
  P196.OriginalMotifSixClockRecurrence.actual196_non_six_mass_clock

example : ∀ {p : Nat}
    (C : MotifDynamics p) (i : Fin p) (k n : Nat)
    (hactual : V ((C.frame i).word k) = Lychrel196.orbit 196 n),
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
          Lychrel196.orbit 196 (n + a + t * r) :=
  P196.OriginalMotifSixClockRecurrence.actual196_bounded_six_clock_recurrence

#print axioms P196.OriginalMotifSixClockRecurrence.positive_phase_copy_gain
#print axioms P196.OriginalMotifSixClockRecurrence.actual196_three_lap_return
#print axioms P196.OriginalMotifSixClockRecurrence.actual196_non_six_mass_clock
#print axioms P196.OriginalMotifSixClockRecurrence.actual196_bounded_six_clock_recurrence
