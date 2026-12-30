import P196.Foundations.LychrelDigitSums

/-!
Exact width on the SAME original alternating iterPairs history.
The existing width_count_identity is reused. Only the symbolic parity
count is specialized here; no coefficient or retained-index table is read.
-/
namespace NeutralNineCap.AlternatingOverflowExactWidth

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem alternating_noOverflowCount
    (L : Nat) (q : Nat→Nat)
    (hclock : ∀ i,carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (t : Nat) :
    noOverflowCount (fun i => (iterPairs q L i).2)
      (fun i => (iterPairs q L i).1) t=(t+1)/2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [noOverflowCount,hclock,ih]
    split <;> omega

/-- Every original row width is exactly its initial width plus the
number of odd times before it. The actual alternating clock is the only
history premise; admissibility is not needed for this identity. -/
theorem infinite_alternation_width
    (L : Nat) (q : Nat→Nat)
    (hclock : ∀ i,carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (t : Nat) :
    (iterPairs q L t).1=L+t/2 := by
  have hw := DecimalWidthGrowth.width_count_identity q L t
  have hc := alternating_noOverflowCount L q hclock t
  rw [hc] at hw
  omega

/-- The same actual even states used by the inward-coordinate theorems
have exact width L+n+1. From time16 onward, original admissibility makes
that width at least9, with no additional width hypothesis. -/
theorem infinite_alternation_even_width
    (L : Nat) (q : Nat→Nat) (hAd : Admissible L q)
    (hclock : ∀ i,carry (iterPairs q L i).2 (iterPairs q L i).1=i%2)
    (n : Nat) (hn : 7≤n) :
    (iterPairs q L (2*(n+1))).1=L+n+1 ∧
      9≤(iterPairs q L (2*(n+1))).1 := by
  have hw := infinite_alternation_width L q hclock (2*(n+1))
  have hdiv : 2*(n+1)/2=n+1 := by omega
  rw [hdiv] at hw
  have he : (iterPairs q L (2*(n+1))).1=L+n+1 := by omega
  have hpositive := hAd.1
  exact ⟨he,by omega⟩

#print axioms infinite_alternation_width
#print axioms infinite_alternation_even_width
end NeutralNineCap.AlternatingOverflowExactWidth
