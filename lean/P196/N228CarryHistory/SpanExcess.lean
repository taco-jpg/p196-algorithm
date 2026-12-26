import P196.N228CarryHistory.SpanFlux

/-!
The excess above the 76-phase carry-span budget has a nonnegative
phase-by-phase decomposition. A strict local excess must be paid by the
global budget; if that budget is at most 76, every corrected phase
inequality is an equality.

The potential uses the same three actual phase-matched masses as SpanFlux.
The endpoint closes by rotation, without identifying the three laps.
The ordinary196 corollary retains the complete seed-entry equality.
No new frame, finite predicate, model semantics or existence claim is added.
-/
namespace N228CarryHistory.SpanExcess
open N228Construction
open N76LiteralBridge.CarryCountCuts
open N228CarryHistory.SpanFlux

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The nonnegative excess in the corrected one-phase span inequality. -/
def stepExcess (Q : Nat → List Nat) (t : Nat) : Int :=
  lapCarrySpan Q t+lapMassSpan Q (t+1)/9-lapMassSpan Q t/9-1

private theorem rotate_span (a b c : Int) :
    span3 b c a=span3 a b c := by
  change
    (if b≤c then (if c≤a then a else c) else (if b≤a then a else b))-
      (if b≤c then (if b≤a then b else a) else (if c≤a then c else a)) =
    (if a≤b then (if b≤c then c else b) else (if a≤c then c else a))-
      (if a≤b then (if a≤c then a else c) else (if b≤c then b else c))
  by_cases hab : a≤b <;> by_cases hac : a≤c <;> by_cases hbc : b≤c
  all_goals
    by_cases hba : b≤a <;> by_cases hca : c≤a <;> by_cases hcb : c≤b
    all_goals simp only [hab,hac,hbc,hba,hca,hcb,ite_true,ite_false]
    all_goals omega

private theorem mass_span_closes (Q : Nat → List Nat) :
    lapMassSpan Q 76=lapMassSpan Q 0 := by
  change span3 (phaseMass Q 76) (phaseMass Q 152) (phaseMass Q 228)=
    span3 (phaseMass Q 0) (phaseMass Q 76) (phaseMass Q 152)
  have h228 : phaseMass Q 228=phaseMass Q 0 := by rfl
  rw [h228]
  exact rotate_span _ _ _

private theorem excess_prefix (Q : Nat → List Nat) (n : Nat) :
    sumPrefix (stepExcess Q) n =
      sumPrefix (lapCarrySpan Q) n+lapMassSpan Q n/9-
        lapMassSpan Q 0/9-(n:Int) := by
  induction n with
  | zero => simp [sumPrefix]
  | succ n ih =>
    change sumPrefix (stepExcess Q) n+stepExcess Q n =
      (sumPrefix (lapCarrySpan Q) n+lapCarrySpan Q n)+
        lapMassSpan Q (n+1)/9-lapMassSpan Q 0/9-((n+1:Nat):Int)
    rw [ih]
    unfold stepExcess
    have hcast : ((n+1:Nat):Int)=(n:Int)+1 := by omega
    rw [hcast]
    omega

private theorem total_excess (Q : Nat → List Nat) :
    sumPrefix (stepExcess Q) 76=totalCarrySpan Q-76 := by
  have h := excess_prefix Q 76
  rw [mass_span_closes Q] at h
  unfold totalCarrySpan
  omega

private theorem nonnegative_sum (f : Nat → Int) :
    ∀ n : Nat, (∀ t, t<n → 0≤f t) → 0≤sumPrefix f n := by
  intro n
  induction n with
  | zero =>
    intro h
    simp [sumPrefix]
  | succ n ih =>
    intro h
    have hp := ih (fun t ht => h t (by omega))
    have hn := h n (by omega)
    change 0≤sumPrefix f n+f n
    omega

private theorem term_le_nonnegative_sum (f : Nat → Int) :
    ∀ n : Nat, (∀ t, t<n → 0≤f t) →
      ∀ t, t<n → f t≤sumPrefix f n := by
  intro n
  induction n with
  | zero =>
    intro h t ht
    omega
  | succ n ih =>
    intro h t ht
    have hp : ∀ i, i<n → 0≤f i := fun i hi => h i (by omega)
    have hn := h n (by omega)
    change f t≤sumPrefix f n+f n
    by_cases htn : t<n
    · have hi := ih hp t htn
      omega
    · have he : t=n := by omega
      rw [he]
      have hs := nonnegative_sum f n hp
      omega

/-- Each phase uses at most the total excess above the global minimum.
The original three-lap correction is retained, rather than bounded away. -/
theorem first228_phase_excess_budget
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (t : Nat) (ht : t<76) :
    0≤stepExcess Q t ∧ stepExcess Q t≤totalCarrySpan Q-76 := by
  have hn : ∀ s, s<76 → 0≤stepExcess Q s := by
    intro s hs
    have h := first228_span_cost_step Q hQ hm s hs
    unfold stepExcess
    omega
  have hb := term_le_nonnegative_sum (stepExcess Q) 76 hn t ht
  rw [total_excess Q] at hb
  exact ⟨hn t ht,hb⟩

/-- Attaining the minimum global budget forces equality at every phase.
No equality of words, masses, individual traces or terminal carries follows. -/
theorem first228_minimum_budget_balance
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (hbudget : totalCarrySpan Q≤76)
    (t : Nat) (ht : t<76) :
    lapCarrySpan Q t+lapMassSpan Q (t+1)/9=lapMassSpan Q t/9+1 := by
  obtain ⟨hlo,hhi⟩ := first228_phase_excess_budget Q hQ hm t ht
  unfold stepExcess at hlo hhi
  omega

/-- A lower bound on any one actual phase excess strengthens the global
necessary budget by precisely the same amount. Positive d gives a strict
improvement; d is not postulated to occur at any phase. -/
theorem first228_phase_excess_strengthens_budget
    (Q : Nat → List Nat) (hQ : First228 Q)
    (hm : (Q 0).sum%3≠0) (t : Nat) (ht : t<76)
    (d : Int) (hd : d≤stepExcess Q t) :
    76+d≤totalCarrySpan Q := by
  have hb := (first228_phase_excess_budget Q hQ hm t ht).2
  omega

/-- Exact ordinary196 entry supplies the nonzero-modulo-three premise,
but the local excess bound remains an explicit additional hypothesis. -/
theorem seed196_phase_excess_strengthens_budget
    (Q : Nat → List Nat) (hQ : First228 Q) (a k entry : Nat)
    (he : N76CycleLift.seed Q a k=Lychrel196.orbit 196 entry)
    (t : Nat) (ht : t<76) (d : Int) (hd : d≤stepExcess Q t) :
    76+d≤totalCarrySpan Q := by
  have hm : (Q 0).sum%3≠0 := by
    intro hz
    exact N152SeedReachability.seed_orbits_disjoint196_of_mass Q a k 0 entry hz he
  exact first228_phase_excess_strengthens_budget Q hQ hm t ht d hd

#print axioms first228_phase_excess_budget
#print axioms first228_minimum_budget_balance
#print axioms first228_phase_excess_strengthens_budget
#print axioms seed196_phase_excess_strengthens_budget
end N228CarryHistory.SpanExcess
