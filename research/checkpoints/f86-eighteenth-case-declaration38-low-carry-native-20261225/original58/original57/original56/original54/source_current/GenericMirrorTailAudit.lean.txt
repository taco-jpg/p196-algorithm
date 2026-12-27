import P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut

set_option autoImplicit false

example
    (v q : Nat → Nat) (V Q s : Nat)
    (hv : Admissible V v) (hq : Admissible Q q)
    (hvG : carry v V = 1) (hWidth : V+1 = Q)
    (hvq : ∀ i, i < Q → nextColumns v V i = q i)
    (hs : 1 ≤ s) (hsV : s ≤ V)
    (hHead : v 0 ≠ 9)
    (hPrevious : v (s-1) = 9)
    (hLow : carry v s = 1)
    (hHigh : carry v (V-s) = 0) :
    carry q (Q-s) = 1 := by
  exact growing_nine_mirror_boundary_forces_high_output_cut
    v q V Q s hv hq hvG hWidth hvq hs hsV hHead hPrevious hLow hHigh

#print axioms growing_nine_mirror_boundary_forces_high_output_cut
