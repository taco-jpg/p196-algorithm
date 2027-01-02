import P196.OriginalCountObserver.ZeroStockPrefixGrowth

namespace P196.OriginalCountObserver.ZeroStockPrefixGrowthAudit
open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalCountObserver.ZeroStockPrefixGrowth
set_option autoImplicit false
set_option Elab.async false

theorem checked_prefix_strict (b : Nat) (xs ys : List Nat) (t : State)
    (hp : PairPath (initial b) xs ys t) (hne : xs ≠ []) (hz : t.low = 0) :
    capValue xs < capValue ys :=
  zero_ended_original_prefix_strict b xs ys t hp hne hz

theorem checked_chain_growth (N : Nat) (caps : Nat → List Nat)
    (hpaths : ∀ i, i < N →
      ∃ b t, PairPath (initial b) (caps i) (caps (i+1)) t ∧
        caps i ≠ [] ∧ t.low = 0) :
    capValue (caps 0) + N ≤ capValue (caps N) :=
  zero_ended_original_chain_growth N caps hpaths

theorem checked_no_cap_cycle (N : Nat) (caps : Nat → List Nat) (hN : 0 < N)
    (hpaths : ∀ i, i < N →
      ∃ b t, PairPath (initial b) (caps i) (caps (i+1)) t ∧
        caps i ≠ [] ∧ t.low = 0)
    (hreturn : caps N = caps 0) : False :=
  no_zero_ended_original_cap_cycle N caps hN hpaths hreturn

#print axioms P196.OriginalCountObserver.ZeroStockPrefixGrowthAudit.checked_prefix_strict
#print axioms P196.OriginalCountObserver.ZeroStockPrefixGrowthAudit.checked_chain_growth
#print axioms P196.OriginalCountObserver.ZeroStockPrefixGrowthAudit.checked_no_cap_cycle

end P196.OriginalCountObserver.ZeroStockPrefixGrowthAudit
