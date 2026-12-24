import P196.PeriodicCapReturn.RightBulkWordPeel
import P196.PeriodicCapReturn.RightWidthSix
import P196.PeriodicCapReturn.Full684QuadNecessity

/-! The precise missing prefix-forcing obligation for physical descent.
The theorem below is conditional: no graph-wide forcing certificate is supplied.
It uses the original complete cap, exact three-cell peeling and the width bound.
The graph premise retains the accepted initial two-cell root filter. -/
namespace PeriodicCapReturn.RightBulkDescent
open N228SpatialThreeBulk RightBulkWordPeel
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Enough to force the complete three-cell free bulk prefix on every
physical cap, at every actual row. Root-only or head-only equality is weaker. -/
theorem no_cut2_caps_of_physical_prefix_forcing
    (hforce : ∀ (R : Nat → List Nat),
      RightCaps 684 (fun t=>tile t 2) R →
      6≤(R 0).length → BulkWordPrefix684 2 R) :
    ∀ (R : Nat → List Nat), ¬RightCaps 684 (fun t=>tile t 2) R := by
  have hall : ∀ n, ∀ (R : Nat → List Nat), (R 0).length=n →
      ¬RightCaps 684 (fun t=>tile t 2) R := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro R hn h
      have hw := RightWidthSix.returning_cut2_width_ge_six684 R h
      have hprefix := hforce R h hw
      have hp := right_caps_peel_word684 2 R h hprefix
      have hl := peel_word_length684 2 R hprefix 0 (by decide)
      have hlt : (peelWord R 0).length<n := by omega
      exact ih _ hlt (peelWord R) rfl hp
  intro R
  exact hall (R 0).length R rfl

def RootPairFilter (p : Nat → List Nat) : Prop :=
  (p 0).take 2∈RightRootSixteen.rootPairs 2

private theorem root_filter_of_cap (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 2) R) :
    RootPairFilter (Full684RetainedPrefix.capPrefixes 4 R) := by
  have hw := RightWidthSix.returning_cut2_width_ge_six684 R h
  cases hz : R 0 with
  | nil =>
    simp only [hz,List.length_nil] at hw
    omega
  | cons a A =>
    cases A with
    | nil =>
      simp only [hz,List.length_cons,List.length_nil] at hw
      omega
    | cons b B =>
      have hp := RightRootSixteen.returning_right_root_pair684
        (2 : Fin 3) R a b B hz h
      change ((R 0).take 4).take 2∈RightRootSixteen.rootPairs 2
      rw [hz]
      change [a,b]∈RightRootSixteen.rootPairs 2
      exact hp

/-- This is the exact sufficient condition relevant to the four-prefix
query: every complete684 cycle with the accepted root filter must have
the entire three-cell bulk prefix at every row. It is an explicit unproved
hypothesis, not an assertion about the saved query or its implementation. -/
theorem no_cut2_caps_of_quad_prefix_forcing
    (hforce : ∀ (p : Nat → List Nat),
      Full684RetainedPrefix.Cycle684 4 2 p → RootPairFilter p →
      ∀ t, t<684 → (p t).take 3=word t 2) :
    ∀ (R : Nat → List Nat), ¬RightCaps 684 (fun t=>tile t 2) R := by
  apply no_cut2_caps_of_physical_prefix_forcing
  intro R h _
  have hc := Full684QuadNecessity.cycle_of_right_caps R h
  have hr := root_filter_of_cap R h
  intro t ht
  have hp := hforce (Full684RetainedPrefix.capPrefixes 4 R) hc hr t ht
  change ((R t).take 4).take 3=word t 2 at hp
  simpa only [List.take_take,show min (3:Nat) 4=3 from rfl] using hp

#print axioms no_cut2_caps_of_physical_prefix_forcing
#print axioms no_cut2_caps_of_quad_prefix_forcing
end PeriodicCapReturn.RightBulkDescent
