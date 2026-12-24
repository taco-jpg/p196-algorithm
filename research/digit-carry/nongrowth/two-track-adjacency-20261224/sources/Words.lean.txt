import P196.Actual196NongrowthAdjacency.Paths
import P196.Drafts.Agent3TwoHistory.ActualWords

namespace P196.Actual196NongrowthAdjacency
open P196.Agent9.InverseFibers

theorem actualFiber_pair_adjacent (ss tt : List Symbol) (xs : List Nat)
    (hfirst : ActualFiber ss xs)
    (hsecond : ActualFiber tt (ss.map Fin.val))
    (hsmall : ∀ z ∈ tt, z.val ≤ 9) : Adjacent xs := by
  exact path_pair_adjacent ss tt 0 0 xs
    (realizes_path ss 0 xs (actual_realizes ss xs hfirst))
    (realizes_path tt 0 (ss.map Fin.val)
      (actual_realizes tt (ss.map Fin.val) hsecond)) hsmall

#print axioms actualFiber_pair_adjacent

end P196.Actual196NongrowthAdjacency
