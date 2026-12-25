import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileReachLoopCut

/-! Exact least reachability through seed-or-incoming cuts.
All rows, representatives, and both original DFA transitions remain fixed.
No numeric clause emitter or global P196 conclusion is asserted. -/
namespace Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness

open Agent107.FoldedDFA
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Every set containing a true Rc cell contains a seed or receives
a genuine native edge from a true Rc cell outside that set. -/
def CutSupport {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) : Prop :=
  ∀ S : ReachDepth.Cell N → Prop,
    (∃ c, S c ∧ rc c.1 c.2.1 c.2.2) →
      (∃ c, S c ∧ Seed M c.1 c.2.1 c.2.2) ∨
        ∃ c, S c ∧ rc c.1 c.2.1 c.2.2 ∧
          NativePredecessor M
            (fun i a b => rc i a b ∧ ¬ S (i, (a, b)))
            c.1 c.2.1 c.2.2

/-- Transport the existing least-Reach boundary theorem along exactness. -/
theorem exact_has_cut_support {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (hexact : ∀ i a b, rc i a b ↔ Reach M i a b) :
    CutSupport M rc := by
  intro S hne
  have hreachable : ∃ c, S c ∧ ReachDepth.ReachCell M c := by
    obtain ⟨c, hS, hrc⟩ := hne
    exact ⟨c, hS, (hexact c.1 c.2.1 c.2.2).1 hrc⟩
  rcases ReachDepth.LoopCut.reachable_cut_seed_or_incoming M S hreachable with hs | hp
  · exact Or.inl hs
  · rcases hp with ⟨⟨target, a, b⟩, hS, hr, hfixed,
      i, hi, letter, hl, out, hrow, p, q, ⟨hprevious, houtside⟩, hin, hout⟩
    exact Or.inr ⟨(target, (a, b)), hS, (hexact target a b).2 hr,
      hfixed, i, hi, letter, hl, out, hrow, p, q,
      ⟨(hexact (profileRep i) p q).2 hprevious, houtside⟩, hin, hout⟩

/-- The set of true cells outside least Reach cannot satisfy its own cut:
a seed is reachable, while an incoming true cell outside this set is reachable. -/
theorem cut_support_subset {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop) (hcuts : CutSupport M rc) :
    ∀ target a b, rc target a b → Reach M target a b := by
  classical
  intro target a b hrc
  apply Classical.byContradiction
  intro hnot
  let S : ReachDepth.Cell N → Prop :=
    fun c => rc c.1 c.2.1 c.2.2 ∧ ¬ Reach M c.1 c.2.1 c.2.2
  rcases hcuts S ⟨(target, (a, b)), ⟨hrc, hnot⟩, hrc⟩ with hs | hp
  · obtain ⟨c, hS, hseed⟩ := hs
    exact hS.2 ((reach_unfold M c.1 c.2.1 c.2.2).2 (Or.inl hseed))
  · rcases hp with ⟨c, hS, _hc, hfixed,
      i, hi, letter, hl, out, hrow, p, q, ⟨hprevious, houtside⟩, hin, hout⟩
    have hreach : Reach M (profileRep i) p q := by
      apply Classical.byContradiction
      intro hbad
      exact houtside ⟨hprevious, hbad⟩
    exact hS.2 ((reach_unfold M c.1 c.2.1 c.2.2).2
      (Or.inr ⟨hfixed, i, hi, letter, hl, out, hrow, p, q, hreach, hin, hout⟩))

/-- With the existing forward rows, all cuts characterize exact least Rc. -/
theorem direct_rows_exact_iff_cut_support {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (hrows : IncomingProfile.DirectRows M (fun i => rc (profileRep i)) last) :
    (∀ target a b, rc target a b ↔ Reach M target a b) ↔ CutSupport M rc := by
  constructor
  · exact exact_has_cut_support M rc
  · intro hcuts target a b
    exact ⟨cut_support_subset M rc hcuts target a b,
      fun hr => reach_subset M rc last hrows hr⟩

/-- The same cut characterization preserves the supplied quotient collectors. -/
theorem quotient_rows_exact_iff_cut_support {N : Nat} (M : DFA N)
    (rc : Nat → Fin N → Fin N → Prop)
    (group : List Nat → Fin N → Fin N → Prop)
    (z : List Nat → Nat → Fin N → Fin N → Prop)
    (y : Nat → Nat → Fin N → Fin N → Prop)
    (last : Nat → Nat → Fin N → Prop)
    (hrows : IncomingProfile.Quotient.Rows M profileRep rc group z y last) :
    (∀ target a b, rc target a b ↔ Reach M target a b) ↔ CutSupport M rc := by
  have hd := IncomingProfile.Quotient.direct_of_rows M profileRep
    IncomingProfile.Table.compatible IncomingProfile.Quotient.Table.rep_retraction
    rc group z y last hrows
  exact direct_rows_exact_iff_cut_support M rc last hd

#print axioms exact_has_cut_support
#print axioms cut_support_subset
#print axioms direct_rows_exact_iff_cut_support
#print axioms quotient_rows_exact_iff_cut_support

end Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.RcLeastWitness.CutExactness
