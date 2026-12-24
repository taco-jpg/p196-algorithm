import P196.X07AdaptiveZeros.OuterTwoPotential

/-! Exact paths in the established two-column relaxation. They reach the
forced two-image inverse prefix (4,10), without an ordinary-orbit claim. -/
namespace X07AdaptiveZeros.ImageTwoPrefixReachable
def seedControls : List Nat := [0,1,1,0,0,1,0,0,0]
def phaseControls : List Nat := [1,0,1,0,1,0,1,0,0,0]

theorem seed_path :
    seedControls.foldl (fun p e => outerTwoNext p.1 p.2 e) (1,0)=(4,10) ∧
    (∀ e ∈ seedControls, e≤1) := by decide

theorem phase16_path :
    phaseControls.foldl (fun p e => outerTwoNext p.1 p.2 e) (8,10)=(4,10) ∧
    (∀ e ∈ phaseControls, e≤1) := by decide

#print axioms seed_path
#print axioms phase16_path
end X07AdaptiveZeros.ImageTwoPrefixReachable

