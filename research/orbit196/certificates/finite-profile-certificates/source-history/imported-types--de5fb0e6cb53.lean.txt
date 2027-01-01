import P196.OriginalMotif196PeriodBound

/-! Complete quantified imported types; no native evaluation is claimed. -/
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalArithmeticGuard (V)

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k t : Nat)
    (hphase : (certificateState C i k t).1 = i),
    ∀ j, certificateState C i k (t * j) =
      (i, k + (certificateState C i 0 t).2 * j) :=
  @P196.OriginalMotif196PeriodBound.motif_phase_cycle_states

example : ∀ {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (k n t : Nat)
    (hactual : V ((C.frame i).word k) = Lychrel196.orbit 196 n)
    (hphase : (certificateState C i k t).1 = i),
    t % 2 = 0 :=
  @P196.OriginalMotif196PeriodBound.actual196_motif_phase_period_even

example : ∀ {p : Nat}
    (C : MotifDynamics p) (i : Fin p) (k n t : Nat)
    (ht : 0 < t)
    (hactual : V ((C.frame i).word k) = Lychrel196.orbit 196 n)
    (hphase : (certificateState C i k t).1 = i),
    8 ≤ t :=
  @P196.OriginalMotif196PeriodBound.actual196_motif_phase_period_at_least_eight

example : ∀ {p : Nat}
    (C : MotifDynamics p) (i : Fin p) (k n t L : Nat)
    (d q : Nat → Nat)
    (hcan : Canonical (Lychrel196.orbit 196 n) d L)
    (hrep : ∀ j, j < L → columnSum d L j = q j)
    (ha : Admissible L q)
    (hentry : foldPrefix L q = (C.frame i).word k)
    (ht : 0 < t)
    (hphase : (certificateState C i k t).1 = i),
    8 ≤ t :=
  @P196.OriginalMotif196PeriodBound.supplied_actual196_motif_phase_period_at_least_eight

#print axioms P196.OriginalMotif196PeriodBound.motif_phase_cycle_states
#print axioms P196.OriginalMotif196PeriodBound.actual196_motif_phase_period_even
#print axioms P196.OriginalMotif196PeriodBound.actual196_motif_phase_period_at_least_eight
#print axioms P196.OriginalMotif196PeriodBound.supplied_actual196_motif_phase_period_at_least_eight
