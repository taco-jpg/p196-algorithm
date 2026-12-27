import P196.W20ScalarT240.Terminal22Preimage171EarlierGuards
import P196.W20ScalarT240.PrefixTreeForest

namespace W20ScalarT240.Terminal22Selected16Forced24HeadsThrough36
open PrefixTreeForest Terminal22Preimage171Earlier
set_option autoImplicit false
set_option Elab.async false

/-- Exact twelve roots from the source-only actual code0/code3 reduction.
Their literal presence does not assert that any root has an actual realization. -/
def seedRows : List (List Nat) := [[8,12,10,5,11,10,9,13,15,11,5,9],[8,12,10,5,11,10,9,13,15,11,5,10],[8,12,10,5,11,10,9,13,16,11,11,9],[8,12,10,5,11,10,9,13,16,11,11,10],[8,12,10,5,11,10,9,13,16,11,11,11],[8,12,10,5,11,10,9,13,16,11,11,12],[8,12,10,5,11,10,9,13,16,11,11,13],[8,12,10,5,11,10,9,13,16,11,11,14],[8,12,10,5,11,10,9,13,16,11,11,15],[8,12,10,5,11,10,9,13,16,11,11,16],[8,12,10,5,11,10,9,13,16,11,11,17],[8,12,10,5,11,10,9,13,16,11,11,18]]

theorem seed_count : seedRows.length=12 := by decide +kernel

/-- All eleven implications retain BOTH inlets, the complete partialEdgeB,
and the same actual oneGuard. An uninstantiated certificate is not a closure. -/
structure Certificate where
  forest : Nat → Forest
  seed_cover : ∀ q : List Nat, q∈seedRows → q∈forestMembers (forest 25)
  steps : ∀ s : Nat, 25≤s → s≤35 →
    forestStepClaim s (forestMembers (forest s)) (forest (s+1)) (oneGuard (s+1))

#print axioms seed_count
end W20ScalarT240.Terminal22Selected16Forced24HeadsThrough36
