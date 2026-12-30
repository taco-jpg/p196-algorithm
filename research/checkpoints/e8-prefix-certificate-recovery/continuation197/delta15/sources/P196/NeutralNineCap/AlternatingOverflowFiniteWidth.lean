import P196.NeutralNineCap.AlternatingOverflowExactWidth

/-! Finite-clock width specialization. The original width-count identity
is reused; no assumption is made about any carry at or beyond K. -/
namespace NeutralNineCap.AlternatingOverflowFiniteWidth
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Only the first t actual clock values enter this finite count. -/
private theorem finite_alternating_noOverflowCount
    (L : Nat) (q : Nat→Nat) (K : Nat)
    (hclock : ∀ i,i<K→carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (t : Nat) (ht : t≤K) :
    noOverflowCount (fun i => (iterPairs q L i).2)
      (fun i => (iterPairs q L i).1) t=(t+1)/2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hi:=ih (by omega)
    have hc:=hclock t (by omega)
    simp only [noOverflowCount,hc,hi]
    split <;> omega

/-- Exact width through the endpoint of a finite alternating clock
window. This does not extend the clock beyond its supplied prefix. -/
theorem finite_alternation_width
    (L : Nat) (q : Nat→Nat) (K : Nat)
    (hclock : ∀ i,i<K→carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (t : Nat) (ht : t≤K) :
    (iterPairs q L t).1=L+t/2 := by
  have hw:=DecimalWidthGrowth.width_count_identity q L t
  have hc:=finite_alternating_noOverflowCount L q K hclock t ht
  rw [hc] at hw
  omega

#print axioms finite_alternation_width
end NeutralNineCap.AlternatingOverflowFiniteWidth
