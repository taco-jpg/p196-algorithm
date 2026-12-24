import P196.Direct196Nongrowth.TripleProductConstraints

/-!
One shared three-temporal-layer carry path cannot contain six, followed
by any finite run of nines, followed by six. The small invariant reuses
the original incoming/outgoing six masks. No complete graph table is
assumed. The final literal shows why the analogous eighteen extension
cannot follow from the product path alone.
-/
namespace Direct196Nongrowth.TripleProductSpacers

open P196.Agent9.InverseFibers
open Direct196Nongrowth.TripleProduct
open Direct196Nongrowth.TripleProductConstraints

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

/-- The old incoming-six mask plus the only additional nine successor. -/
def sixNineClosure (q : ProductState) : Bool :=
  ([8,13,24,25,29,41,45,57,61] : List Nat).contains q.val

theorem incoming_six_in_closure : ∀ q : ProductState,
    incomingSix q = true → sixNineClosure q = true := by
  decide

/-- The same complete three-layer state is retained at the middle edge. -/
theorem nine_preserves_six_closure : ∀ p q : ProductState,
    sixNineClosure p = true → edgeB (9 : Symbol) p q = true →
      sixNineClosure q = true := by
  decide

theorem closure_disjoint_outgoing : ∀ q : ProductState,
    ¬ (sixNineClosure q = true ∧ outgoingSix q = true) := by
  decide

/-- Induction preserves a single actual state stream through all nines. -/
theorem six_nine_closure_path : ∀ k : Nat, ∀ s : Nat → ProductState,
    sixNineClosure (s 0) = true →
    (∀ i, i < k → edgeB (9 : Symbol) (s i) (s (i + 1)) = true) →
    sixNineClosure (s k) = true := by
  intro k
  induction k with
  | zero =>
      intro s hstart _hmid
      exact hstart
  | succ k ih =>
      intro s hstart hmid
      have hk := ih s hstart
        (fun i hi => hmid i (Nat.lt_trans hi (Nat.lt_succ_self k)))
      exact nine_preserves_six_closure (s k) (s (k + 1)) hk
        (hmid k (Nat.lt_succ_self k))

/-- Includes k=0, while all positive runs keep the SAME internal states. -/
theorem six_nine_spacers_impossible (k : Nat) (p r : ProductState)
    (s : Nat → ProductState)
    (hleft : edgeB (6 : Symbol) p (s 0) = true)
    (hmid : ∀ i, i < k → edgeB (9 : Symbol) (s i) (s (i + 1)) = true)
    (hright : edgeB (6 : Symbol) (s k) r = true) : False := by
  have hstart := incoming_six_in_closure (s 0) (six_masks p (s 0) hleft).1
  have hend := six_nine_closure_path k s hstart hmid
  exact closure_disjoint_outgoing (s k) ⟨hend, (six_masks (s k) r hright).2⟩

/-- A product-level counterpath only; no whole-word realization or
membership in the ordinary196 orbit is asserted. -/
theorem eighteen_nine_eighteen_path :
    edgeB (18 : Symbol) (21 : ProductState) (43 : ProductState) = true ∧
    edgeB (9 : Symbol) (43 : ProductState) (23 : ProductState) = true ∧
    edgeB (18 : Symbol) (23 : ProductState) (42 : ProductState) = true := by
  decide

#print axioms incoming_six_in_closure
#print axioms nine_preserves_six_closure
#print axioms closure_disjoint_outgoing
#print axioms six_nine_closure_path
#print axioms six_nine_spacers_impossible
#print axioms eighteen_nine_eighteen_path

end Direct196Nongrowth.TripleProductSpacers
