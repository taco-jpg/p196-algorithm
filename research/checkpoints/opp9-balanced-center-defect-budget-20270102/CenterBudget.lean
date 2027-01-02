import Std

/-!
Arithmetic layer for the balanced Opp9 / isolated terminal-defect coupling.
The actual physical hypotheses come from the exact carry argument in README.md:
the original two-front ledger and the centered 18-guard defect recurrence.
This does not assert that the hypotheses survive contact.
Source-only draft pending strict Lean 4.19 and kernel replay.
-/
namespace Opp9BalancedCenterBudget

set_option autoImplicit false

/-- Summing the exact one-clock support-width update. -/
theorem defectWidth
    (d G E g e : Nat → Nat)
    (hd0 : d 0 = 2)
    (hG0 : G 0 = 0)
    (hE0 : E 0 = 0)
    (hd : ∀ t, d (t+1) = d t + g t + 2*e t)
    (hG : ∀ t, G (t+1) = G t + g t)
    (hE : ∀ t, E (t+1) = E t + e t) :
    ∀ t, d t = 2 + G t + 2*E t := by
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Nat.succ_eq_add_one, hd t, hG t, hE t, ih]
    omega

/-- Number of ordinary pair slots between the right gap tip and the
first non-18 terminal defect, when the two separated recurrences apply.
All quantities are signed here to avoid truncated subtraction. -/
theorem coupledBudget
    (m m0 y y0 c eps G E RR : Int)
    (hm : 2*m + eps = 2*m0 + G)
    (hy : y = y0 + RR)
    (hdefect : 2*c + eps = 2 + G + 2*E) :
    m-1-y-c = m0-1-y0-1-RR-E := by
  omega

/-- Any separated state whose complete right depth is bounded has
bounded cumulative growth, regardless of the left-front calendar. -/
theorem boundedDepthGrowth
    (s c eps G E B : Int)
    (hdefect : 2*c + eps = 2 + G + 2*E)
    (hsep : c ≤ s)
    (hdepth : s ≤ B)
    (heps : eps ≤ 1)
    (hE : 0 ≤ E) :
    G ≤ 2*B - 1 := by
  omega

/-- Even cofinally bounded right depth precludes an infinite uninterrupted
separated epoch with cumulative growth tending to infinity.
This is a necessary condition on the exact physical histories, not a
claim about contact or the original orbit beyond that epoch. -/
theorem noCofinalBoundedDepth
    (s c eps G E : Nat → Int) (B : Int)
    (hdefect : ∀ t, 2*c t + eps t = 2 + G t + 2*E t)
    (hsep : ∀ t, c t ≤ s t)
    (heps : ∀ t, eps t ≤ 1)
    (hE : ∀ t, 0 ≤ E t)
    (hgrow : ∀ K : Int, ∃ T : Nat, ∀ t : Nat, T ≤ t → K < G t)
    (hvisits : ∀ T : Nat, ∃ t : Nat, T ≤ t ∧ s t ≤ B) :
    False := by
  obtain ⟨T,hT⟩ := hgrow (2*B-1)
  obtain ⟨t,ht,hdepth⟩ := hvisits T
  have hlo := hT t ht
  have hhi := boundedDepthGrowth (s t) (c t) (eps t) (G t) (E t) B
    (hdefect t) (hsep t) hdepth (heps t) (hE t)
  omega

#print axioms defectWidth
#print axioms coupledBudget
#print axioms boundedDepthGrowth
#print axioms noCofinalBoundedDepth

end Opp9BalancedCenterBudget
