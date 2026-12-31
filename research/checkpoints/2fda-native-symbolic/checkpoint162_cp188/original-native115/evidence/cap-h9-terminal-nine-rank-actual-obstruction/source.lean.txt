import P196.C2NineAncestorActual
import P196.Actual196C2BOneHNineTerminalRankCertificate
import P196.Actual196C2BOneHNineRetainedLowAncestry

/-!
The eight SAME terminal sources are excluded by the new complete finite
ancestor certificate. The accepted terminal-source and retained-low histories
supply the actual predecessor witnesses without new age or width premises.
Both retained low roots are removed; the earlier local-word witness remains
a valid local model and was never an actual-orbit witness.
No original FirstHit-only or global196 claim is made in this standalone module.
-/
namespace Actual196C2BOneHNineTerminalRootsObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open C2NineAncestorActual
open Actual196C2BOneHNineTerminalRankTable
open Actual196C2BOneHNineTerminalRankCertificate
open Actual196C2BOneHNineParentLowNinth
open Actual196C2BOneHNineRetainedLowAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_terminal_nine_roots_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9 ∈ terminalRoots) : False := by
  exact nine_ancestor_dead_actual_impossible (terminal_roots_dead hp)
    t L d hL hd rfl

theorem actual_terminal_twelve_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=[1,4,6,5,7,15,5,8,12]) : False := by
  have hist := actual_terminal_twelve_source_history t L d hL hd hp
  obtain ⟨e,K,he,hK,_hage,_hwidth,_hmode,_hmap,hmem,_hremaining⟩ :=
    hist.predecessor
  have hroots : wordPrefix (columnSum e K) 9 ∈ terminalRoots := by
    simpa only [terminalRoots,terminalTwelvePredecessors] using hmem
  exact actual_terminal_nine_roots_impossible (t-1) K e (by omega) he hroots

theorem retained_low_root_history_impossible
    (t L x : Nat) (d : Nat → Nat)
    (hist : RetainedLowRootHistory t L x d) : False := by
  have hL : 9≤L := by have := hist.width; omega
  obtain ⟨e,b,c,_he,_hb,hc,_hpE,_hpB,hpC,_hremaining⟩ := hist.earlier
  exact actual_terminal_twelve_impossible (t-3) L c hL hc hpC

theorem actual_retained_low_root_impossible
    (t L x : Nat) (d : Nat → Nat)
    (hL : 9≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 9=[9,14,11,5,4,5,9,11,x])
    (hx : 1≤x ∧ x≤2) : False := by
  exact retained_low_root_history_impossible t L x d
    (actual_retained_low_root_history t L x d hL hd hp hx)

#print axioms actual_terminal_nine_roots_impossible
#print axioms actual_terminal_twelve_impossible
#print axioms retained_low_root_history_impossible
#print axioms actual_retained_low_root_impossible
end Actual196C2BOneHNineTerminalRootsObstruction
