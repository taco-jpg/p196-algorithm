import P196.Direct196Nongrowth.TripleProduct

/-!
Two focused shared-state obstructions in the three-layer product.
The finite masks are necessary edge projections only. Both adjacent
edges retain the SAME intermediate state in all three temporal layers.
The complete 668-edge computational table is not used as an axiom.
-/
namespace Direct196Nongrowth.TripleProductConstraints

open P196.Agent9.InverseFibers Direct196Nongrowth.TripleProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def incomingSix (q : ProductState) : Bool :=
  ([8,24,25,29,41,45,57,61] : List Nat).contains q.val

def outgoingSix (p : ProductState) : Bool :=
  ([4,22,30,36,38,46,54,62] : List Nat).contains p.val

def incomingEighteen (q : ProductState) : Bool :=
  ([42,43,46,58,59,62] : List Nat).contains q.val

def outgoingEighteen (p : ProductState) : Bool :=
  ([21,23,29,53,55,61] : List Nat).contains p.val

theorem six_masks : ∀ p q : ProductState,
    edgeB (6 : Symbol) p q = true →
      incomingSix q = true ∧ outgoingSix p = true := by
  decide

theorem eighteen_masks : ∀ p q : ProductState,
    edgeB (18 : Symbol) p q = true →
      incomingEighteen q = true ∧ outgoingEighteen p = true := by
  decide

private theorem six_masks_disjoint : ∀ q : ProductState,
    ¬ (incomingSix q = true ∧ outgoingSix q = true) := by
  decide

private theorem eighteen_masks_disjoint : ∀ q : ProductState,
    ¬ (incomingEighteen q = true ∧ outgoingEighteen q = true) := by
  decide

/-- Independently possible scalar sixes cannot occur in adjacent columns
of the same three-layer path. -/
theorem no_six_six (p q r : ProductState)
    (hp : edgeB (6 : Symbol) p q = true)
    (hq : edgeB (6 : Symbol) q r = true) : False := by
  exact six_masks_disjoint q ⟨(six_masks p q hp).1, (six_masks q r hq).2⟩

/-- The corresponding repeated-eighteen exclusion keeps the same middle
state rather than quantifying separate witnesses for the two columns. -/
theorem no_eighteen_eighteen (p q r : ProductState)
    (hp : edgeB (18 : Symbol) p q = true)
    (hq : edgeB (18 : Symbol) q r = true) : False := by
  exact eighteen_masks_disjoint q
    ⟨(eighteen_masks p q hp).1, (eighteen_masks q r hq).2⟩

#print axioms six_masks
#print axioms eighteen_masks
#print axioms no_six_six
#print axioms no_eighteen_eighteen

end Direct196Nongrowth.TripleProductConstraints
