import P196.Direct196Overflow.AZeroAbsorbingLow
import P196.Direct196Overflow.AZeroFullColumns

/-!
Both complementary absorbing patterns are impossible on complete physical
successor rows. The finite window retains the actual coefficient functions,
full successor map and original carry meeting. This separate source is
excluded from the frozen follower11 native packet.
-/
namespace Direct196Overflow.AZeroActualDualTrap
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private theorem physical_window_excludes
    (Bad : State → State → Prop)
    (hbad : ∀ (fs es : Nat → State) (xs ys : Nat → Nat) (n : Nat),
      Bad (fs 0) (es 0) →
      (∀ j, j < n →
        Transition (fs j) (xs j) (fs (j+1)) ∧
        Transition (es j) (ys j) (es (j+1)) ∧
        emit (fs j) (xs j) (fs (j+1)).high = ys j) →
      (fs n).low = (fs 0).high → False)
    (f e : Nat → Nat) (WF WE k : Nat)
    (hf : Admissible WF f) (he : Admissible WE e)
    (hwidth : WF ≤ WE) (hk : 2*k ≤ WF)
    (hmap : ∀ j, j < WF → nextColumns f WF j = e j) :
    ¬ Bad (actualState WF f k) (actualState WE e k) := by
  intro htrap
  let n := WF - 2*k
  apply hbad
    (fun j => actualState WF f (k+j))
    (fun j => actualState WE e (k+j))
    (fun j => f (k+j)) (fun j => e (k+j)) n
  · simpa only [Nat.add_zero] using htrap
  · intro j hj
    have hF : k+j < WF := by dsimp only [n] at hj; omega
    have hE : k+j < WE := by omega
    have hi : k+(j+1) = (k+j)+1 := by omega
    refine ⟨?_,?_,?_⟩
    · simpa only [hi] using
        AZeroFullColumns.actual_transition_full WF f hf (k+j) hF
    · simpa only [hi] using
        AZeroFullColumns.actual_transition_full WE e he (k+j) hE
    · simpa only [hi] using
        (AZeroFullColumns.actual_emit_full WF f hf (k+j) hF).trans
          (hmap (k+j) hF)
  · change carry f (k+n) = carry f (WF-(k+0))
    congr 1
    dsimp only [n]
    omega

/-- Every complete physical successor avoids the high-carry pattern. -/
theorem physical_successor_avoids_high_trap
    (f e : Nat → Nat) (WF WE k : Nat)
    (hf : Admissible WF f) (he : Admissible WE e)
    (hwidth : WF ≤ WE) (hk : 2*k ≤ WF)
    (hmap : ∀ j, j < WF → nextColumns f WF j = e j) :
    ¬ AZeroAbsorbingHigh.HighTrapped
      (actualState WF f k) (actualState WE e k) := by
  exact physical_window_excludes
    AZeroAbsorbingHigh.HighTrapped
    AZeroAbsorbingHigh.no_high_trapped_matching_path
    f e WF WE k hf he hwidth hk hmap

/-- Every complete physical successor avoids the low-carry pattern. -/
theorem physical_successor_avoids_low_trap
    (f e : Nat → Nat) (WF WE k : Nat)
    (hf : Admissible WF f) (he : Admissible WE e)
    (hwidth : WF ≤ WE) (hk : 2*k ≤ WF)
    (hmap : ∀ j, j < WF → nextColumns f WF j = e j) :
    ¬ AZeroAbsorbingLow.LowTrapped
      (actualState WF f k) (actualState WE e k) := by
  exact physical_window_excludes
    AZeroAbsorbingLow.LowTrapped
    AZeroAbsorbingLow.no_low_trapped_matching_path
    f e WF WE k hf he hwidth hk hmap

#print axioms physical_successor_avoids_high_trap
#print axioms physical_successor_avoids_low_trap
end Direct196Overflow.AZeroActualDualTrap
