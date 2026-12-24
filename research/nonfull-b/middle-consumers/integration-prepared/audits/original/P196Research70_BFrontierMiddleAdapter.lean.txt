import P196Research70.BFrontierMiddleAdapter

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (t L m : Nat) (d e : Nat → Nat),
      110 ≤ t →
      2 * m + 9 ≤ L →
      Canonical (orbit 196 t) d L →
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 →
      Canonical (orbit 196 (t - 1)) e L →
      let c : Nat := L - 2 * (m + 4);
      1 ≤ c ∧ L = 2 * (m + 4) + c ∧
        ∃ h : P196Research13.BMiddleActual.MiddleHistory t m c d,
          (∀ i, i < L → h.source i = e i) ∧
          (∀ i, i < c →
            d (m + 4 + i) =
              output (fun j => columnSum h.source L (m + 4 + j)) i) ∧
          value (fun i => d (m + 4 + i)) c =
            value (fun i => h.source (m + 4 + i)) c +
              value (reflected (fun i => h.source (m + 4 + i)) c) c :=
  P196Research70.BFrontierMiddleAdapter.actual_B_frontier_middle_contract

#print axioms P196Research70.BFrontierMiddleAdapter.actual_B_frontier_middle_contract
