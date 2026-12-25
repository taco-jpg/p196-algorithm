import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRankSoundness
import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachDepth

/-! Bounded selected-predecessor ranks characterize the original least Rc.
This joins the existing depth witness with ranked-support soundness.
The forward rows, DFA, profile representatives and collectors stay fixed.
No numerical encoding or global P196 conclusion is asserted. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RankExactness

open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The finite carrier bound applies to true cells. Each true nonseed cell
has one selected genuine predecessor of strictly smaller natural rank. -/
def BoundedRankedSupport {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (rank : Nat → Fin N → Fin N → Nat) : Prop :=
  (∀ i a b, rc i a b → rank i a b < 45 * N * N) ∧
    RankSoundness.RankedSupport M rc rank

/-- Any relation already equal to the original Reach admits bounded ranks.
Transport the existing minimum-depth predecessor along the same equality. -/
theorem exact_has_bounded_rank {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (hexact : ∀ i a b, rc i a b ↔ Reach M i a b) :
    ∃ rank : Nat → Fin N → Fin N → Nat,
      BoundedRankedSupport M rc rank := by
  classical
  refine ⟨(fun i a b => ReachDepth.depth M (i, (a, b))), ?_, ?_⟩
  · intro i a b hrc
    exact ReachDepth.depth_lt_product M (i, (a, b)) ((hexact i a b).1 hrc)
  · intro target a b hrc
    by_cases hseed : Seed M target a b
    · exact Or.inl hseed
    · have hp := ReachDepth.depth_native_predecessor M target a b
        ((hexact target a b).1 hrc) hseed
      rcases hp with ⟨hfixed, i, hi, letter, hl, out, hrow,
        p, q, hprevious, hin, hout⟩
      refine Or.inr ⟨hfixed, i, hi, letter, hl, out, hrow,
        p, q, ?_, hin, hout⟩
      exact ⟨(hexact (profileRep i) p q).2 hprevious.1, hprevious.2⟩

/-- For the same existing direct rows, bounded selected-predecessor ranks
are equivalent to exactness of every Rc cell, including nonrepresentatives. -/
theorem direct_rows_exact_iff_bounded_rank {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (hrows : IncomingProfile.DirectRows M (fun i => rc (profileRep i)) last) :
    (∀ target a b, rc target a b ↔ Reach M target a b) ↔
      ∃ rank : Nat → Fin N → Fin N → Nat,
        BoundedRankedSupport M rc rank := by
  constructor
  · exact exact_has_bounded_rank M rc
  · rintro ⟨rank, _, hsupport⟩
    exact RankSoundness.ranked_direct_rows_exact M rc last rank hrows hsupport

/-- The accepted quotient-row translation yields the same equivalence
without changing any supplied group, z, route or last-output collector. -/
theorem quotient_rows_exact_iff_bounded_rank {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (hrows : IncomingProfile.Quotient.Rows M profileRep rc group z y last) :
    (∀ target a b, rc target a b ↔ Reach M target a b) ↔
      ∃ rank : Nat → Fin N → Fin N → Nat,
        BoundedRankedSupport M rc rank := by
  constructor
  · exact exact_has_bounded_rank M rc
  · rintro ⟨rank, _, hsupport⟩
    exact RankSoundness.ranked_quotient_rows_exact
      M rc group z y last rank hrows hsupport

#print axioms exact_has_bounded_rank
#print axioms direct_rows_exact_iff_bounded_rank
#print axioms quotient_rows_exact_iff_bounded_rank

end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RankExactness
