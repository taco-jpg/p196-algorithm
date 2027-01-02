import P196.OriginalMotifSaturatedAlternation

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent4.Saturation P196.Agent4.WholeWord

set_option autoImplicit false

example : ∀ (s : Nat → Prefix) (e : Nat → Nat) (p : Nat)
    (hv : ∀ i, i < p → Valid (s i))
    (he : ∀ i, i < p → e i ≤ 1)
    (hs : ∀ i, i < p → (advance (s i) (e i)).1 = s (i + 1))
    (hclose : s p = s 0)
    (hsaturated : 2 * total (fun i => (advance (s i) (e i)).2) p = p),
    ∀ i, i < p →
      82 * (advance (s i) (e i)).2 + potential (s (i + 1)) =
        41 + potential (s i) ∧
      clock (s (i + 1)) = (clock (s i) + 1) % 8 :=
  P196.OriginalMotifSaturatedAlternation.saturated_closed_prefix_edge_tight

example : ∀ (s : Nat → Prefix) (e : Nat → Nat) (p : Nat) (hp : 0 < p)
    (he : ∀ i, i < p → e i ≤ 1)
    (hs : ∀ i, i < p → (advance (s i) (e i)).1 = s (i + 1))
    (hclose : s p = s 0)
    (hc : ∀ i, i < p → clock (s (i + 1)) = (clock (s i) + 1) % 8),
    ∀ i, i < p →
      (advance (s i) (e i)).2 +
        (advance (s ((i + 1) % p)) (e ((i + 1) % p))).2 = 1 :=
  P196.OriginalMotifSaturatedAlternation.clocked_closed_prefix_alternates

example : ∀ (s : Nat → Prefix) (e : Nat → Nat) (p : Nat) (hp : 0 < p)
    (hv : ∀ i, i < p → Valid (s i))
    (he : ∀ i, i < p → e i ≤ 1)
    (hs : ∀ i, i < p → (advance (s i) (e i)).1 = s (i + 1))
    (hclose : s p = s 0)
    (hsaturated : 2 * total (fun i => (advance (s i) (e i)).2) p = p),
    ∀ i, i < p →
      (advance (s i) (e i)).2 +
        (advance (s ((i + 1) % p)) (e ((i + 1) % p))).2 = 1 :=
  P196.OriginalMotifSaturatedAlternation.saturated_closed_prefix_alternates

example : ∀ (q : Nat → Nat) (L p : Nat) (hp : 0 < p)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hreturn : prefix3 (iterPairs q L p).2 = prefix3 q)
    (hwidth : 2 * (iterPairs q L p).1 = 2 * L + p),
    ∀ i, i < p → overflowAt q L i + overflowAt q L ((i + 1) % p) = 1 :=
  P196.OriginalMotifSaturatedAlternation.actual_saturated_prefix_alternates

example : advance ⟨17, 5, 0⟩ 0 = advance ⟨17, 5, 0⟩ 1 ∧
      82 * (advance ⟨17, 5, 0⟩ 0).2 +
          potential (advance ⟨17, 5, 0⟩ 0).1 =
        41 + potential ⟨17, 5, 0⟩ ∧
      (0 : Nat) ≠ 1 :=
  P196.OriginalMotifSaturatedAlternation.tight_prefix_inner_carry_ambiguous

#print axioms P196.OriginalMotifSaturatedAlternation.saturated_closed_prefix_edge_tight
#print axioms P196.OriginalMotifSaturatedAlternation.clocked_closed_prefix_alternates
#print axioms P196.OriginalMotifSaturatedAlternation.saturated_closed_prefix_alternates
#print axioms P196.OriginalMotifSaturatedAlternation.actual_saturated_prefix_alternates
#print axioms P196.OriginalMotifSaturatedAlternation.tight_prefix_inner_carry_ambiguous
