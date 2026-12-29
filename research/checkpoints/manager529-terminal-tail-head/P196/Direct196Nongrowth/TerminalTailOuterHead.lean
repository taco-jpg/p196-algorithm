import P196.Direct196Nongrowth.EarlierOuterPhysical

/-!
A physical growth100 tail with final outer column at most nine starts with
outer column ten or eleven. The same whole rows and actual widths are retained.
This supplies the head premise for an earlier-history cover without importing
the source-only 25-case head refinement or a selected-seed assertion.
-/
namespace P196.Direct196Nongrowth.TerminalTailOuterHead

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.EarlierOuterPhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem scalar_tail_head (a b c d : Nat)
    (h0 : OuterStep a b 1) (h1 : OuterStep b c 0) (h2 : OuterStep c d 0)
    (hd : d ≤ 9) : a = 10 ∨ a = 11 := by
  simp only [OuterStep, Nat.zero_ne_one, Nat.one_ne_zero,
    true_and, false_and, false_or, or_false] at h0 h1 h2
  omega

/-- A seven-input physical supplier. The final bound applies to the third
actual successor of the supplied source, with widths L,L+1,L+1,L+1. -/
theorem physical_tail100_source_head
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hcG : carry u L = 1)
    (hcE : carry (nextColumns u L) (L + 1) = 0)
    (hcQ : carry (nextColumns (nextColumns u L) (L + 1)) (L + 1) = 0)
    (hD : nextColumns (nextColumns (nextColumns u L) (L + 1)) (L + 1) 0 ≤ 9) :
    u 0 = 10 ∨ u 0 = 11 := by
  let e := nextColumns u L
  let q := nextColumns e (L + 1)
  let d := nextColumns q (L + 1)
  change carry e (L + 1) = 0 at hcE
  change carry q (L + 1) = 0 at hcQ
  change d 0 ≤ 9 at hD
  have he : Admissible (L + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next u L hu
  have hq : Admissible (L + 1) q := by
    simpa only [nextWidth, hcE, if_true] using
      NormalizationBridge.admissible_next e (L + 1) he
  have h0 := physical_outer_step u L hu
  have h1 := physical_outer_step e (L + 1) he
  have h2 := physical_outer_step q (L + 1) hq
  rw [hcG] at h0
  rw [hcE] at h1
  rw [hcQ] at h2
  exact scalar_tail_head (u 0) (e 0) (q 0) (d 0) h0 h1 h2 hD

/-- The source is the SAME supplied canonical representative of the literal
196 orbit. All tail conditions concern its actual normalized successors. -/
theorem canonical196_tail100_source_head
    (t L : Nat) (g : Nat → Nat)
    (hg : Canonical (orbit 196 t) g L)
    (hcG : carry (columnSum g L) L = 1)
    (hcE : carry (nextColumns (columnSum g L) L) (L + 1) = 0)
    (hcQ : carry (nextColumns (nextColumns (columnSum g L) L) (L + 1)) (L + 1) = 0)
    (hD : nextColumns (nextColumns (nextColumns (columnSum g L) L) (L + 1)) (L + 1) 0 ≤ 9) :
    columnSum g L 0 = 10 ∨ columnSum g L 0 = 11 := by
  exact physical_tail100_source_head (columnSum g L) L
    (NormalizationBridge.canonical_admissible _ _ _ hg) hcG hcE hcQ hD

#print axioms physical_tail100_source_head
#print axioms canonical196_tail100_source_head

end P196.Direct196Nongrowth.TerminalTailOuterHead
