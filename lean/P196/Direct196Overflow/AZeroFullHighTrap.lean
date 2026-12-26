import P196.Direct196Overflow.AZeroAbsorbingHigh
import P196.Direct196Overflow.AZeroFullColumns

/-!
High-trap persistence reaches the end of the SAME original source row.
Accepted full-column compatibility includes the columns beyond the folded
half. The terminal source high carry is carry f 0, so no folded-room or
starting-index bound is required.
-/
namespace Direct196Overflow.AZeroFullHighTrap
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroFullColumns
set_option autoImplicit false
set_option Elab.async false

theorem physical_successor_avoids_high_trap_full :
    ∀ (f e : Nat → Nat) (WF WE k : Nat)
    (_hf : Admissible WF f) (_he : Admissible WE e)
    (_hwidth : WF ≤ WE)
    (_hmap : ∀ j, j < WF → nextColumns f WF j = e j),
    ¬ HighTrapped (actualState WF f k) (actualState WE e k) := by
  intro f e WF WE k hf he hwidth hmap htrap
  let n := WF-k
  have hfinish := high_trapped_path
    (fun j => actualState WF f (k+j))
    (fun j => actualState WE e (k+j))
    (fun j => f (k+j)) (fun j => e (k+j)) n
    (by simpa only [Nat.add_zero] using htrap)
    (by
      intro j hj
      have hF : k+j < WF := by dsimp only [n] at hj; omega
      have hE : k+j < WE := by omega
      have hi : k+(j+1) = (k+j)+1 := by omega
      refine ⟨?_,?_,?_⟩
      · simpa only [hi] using actual_transition_full WF f hf (k+j) hF
      · simpa only [hi] using actual_transition_full WE e he (k+j) hE
      · simpa only [hi] using
          (actual_emit_full WF f hf (k+j) hF).trans (hmap (k+j) hF))
  have hend : WF-(k+n) = 0 := by dsimp only [n]; omega
  have hh : DecimalDigits.carry f (WF-(k+n)) = 1 := hfinish.2.2.1
  rw [hend] at hh
  change (0 : Nat) = 1 at hh
  omega

#print axioms physical_successor_avoids_high_trap_full
end Direct196Overflow.AZeroFullHighTrap
