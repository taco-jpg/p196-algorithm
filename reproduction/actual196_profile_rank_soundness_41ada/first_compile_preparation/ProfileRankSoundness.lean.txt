import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcLeastWitness

/-! Soundness of a strictly decreasing selected native predecessor.
The rank constrains one witness for each true nonseed cell, not every edge.
Together with the existing forward rows this identifies Rc with actual Reach.
No numeric rank encoding, new DFA, or global P196 conclusion is asserted. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RankSoundness

open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A true cell is the actual seed or has a real native predecessor of smaller rank.
Both DFA transitions, the native row, and the fixed representative are retained. -/
def RankedSupport {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (rank : Nat → Fin N → Fin N → Nat) : Prop :=
  ∀ target a b, rc target a b →
    Seed M target a b ∨
      NativePredecessor M
        (fun i p q => rc i p q ∧ rank i p q < rank target a b) target a b

/-- Natural-number descent excludes true cells without an actual seed path.
No finite bound or claim that every incoming edge decreases is required. -/
theorem ranked_support_subset_reach {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (rank : Nat → Fin N → Fin N → Nat)
    (hsupport : RankedSupport M rc rank) :
    ∀ target a b, rc target a b → Reach M target a b := by
  have descend : ∀ n, ∀ target a b,
      rank target a b = n → rc target a b → Reach M target a b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro target a b hrank hrc
      rcases hsupport target a b hrc with hseed | hprevious
      · exact (reach_unfold M target a b).2 (Or.inl hseed)
      · rcases hprevious with ⟨hfixed, i, hi, letter, hl, out, hrow,
          p, q, hp, hin, hout⟩
        have hlt : rank (profileRep i) p q < n := by
          simpa only [hrank] using hp.2
        have hpReach : Reach M (profileRep i) p q :=
          ih (rank (profileRep i) p q) hlt (profileRep i) p q rfl hp.1
        exact (reach_unfold M target a b).2
          (Or.inr ⟨hfixed, i, hi, letter, hl, out, hrow,
            p, q, hpReach, hin, hout⟩)
  intro target a b hrc
  exact descend (rank target a b) target a b rfl hrc

/-- Existing forward rows provide the reverse inclusion on the same DFA.
The supplied last-output witness and all original finish conditions are unchanged. -/
theorem ranked_direct_rows_exact {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (rank : Nat → Fin N → Fin N → Nat)
    (hrows : IncomingProfile.DirectRows M (fun i => rc (profileRep i)) last)
    (hsupport : RankedSupport M rc rank) :
    ∀ target a b, rc target a b ↔ Reach M target a b := by
  intro target a b
  constructor
  · exact ranked_support_subset_reach M rc rank hsupport target a b
  · intro hr
    exact reach_subset M rc last hrows hr

/-- Apply the accepted quotient-to-direct translation without rebuilding collectors.
This is pointwise exactness for any supplied quotient rows satisfying ranked support. -/
theorem ranked_quotient_rows_exact {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (rank : Nat → Fin N → Fin N → Nat)
    (hrows : IncomingProfile.Quotient.Rows M profileRep rc group z y last)
    (hsupport : RankedSupport M rc rank) :
    ∀ target a b, rc target a b ↔ Reach M target a b := by
  have hd := IncomingProfile.Quotient.direct_of_rows M profileRep
    IncomingProfile.Table.compatible IncomingProfile.Quotient.Table.rep_retraction
    rc group z y last hrows
  exact ranked_direct_rows_exact M rc last rank hd hsupport

#print axioms ranked_support_subset_reach
#print axioms ranked_direct_rows_exact
#print axioms ranked_quotient_rows_exact

end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.RankSoundness
