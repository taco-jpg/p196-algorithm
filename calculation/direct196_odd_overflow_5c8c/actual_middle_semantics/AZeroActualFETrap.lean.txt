import P196.Direct196Overflow.AZeroAbsorbingPair
import P196.Direct196Overflow.AZeroFullColumns

/-!
The absorbing F/E pair cannot occur at a physical common folded cut.
The SAME coefficient functions supply every column of the remaining window.
Its final low carry is literally the initial reflected high carry.
No graph census, mask or terminal binary word replaces this equality.
-/
namespace Direct196Overflow.AZeroActualFETrap
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingPair
set_option autoImplicit false
set_option Elab.async false

/-- Every complete physical successor pair avoids the absorbing state. -/
theorem physical_successor_avoids_trap
    (f e : Nat → Nat) (WF WE k : Nat)
    (hf : Admissible WF f) (he : Admissible WE e)
    (hwidth : WF ≤ WE) (hk : 2*k ≤ WF)
    (hmap : ∀ j, j < WF → nextColumns f WF j = e j) :
    ¬ Trapped (actualState WF f k) (actualState WE e k) := by
  intro htrap
  let n := WF - 2*k
  apply no_finite_matching_path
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

/-- Apply the obstruction to the original F/E rows of the196 history.
Their canonical clocks and complete supplied successor map are retained. -/
theorem same_selected_F_E_avoids_trap
    (t L k : Nat) (f e : Nat → Nat)
    (hf : Canonical (orbit 196 (t-2)) f (L-1))
    (he : Canonical (orbit 196 (t-1)) e L)
    (hmap : ∀ j, j < L →
      nextColumns (columnSum f (L-1)) (L-1) j = columnSum e L j)
    (hk : 2*k ≤ L-1) :
    ¬ Trapped (actualState (L-1) (columnSum f (L-1)) k)
      (actualState L (columnSum e L) k) := by
  apply physical_successor_avoids_trap
    (columnSum f (L-1)) (columnSum e L) (L-1) L k
    (NormalizationBridge.canonical_admissible _ _ _ hf)
    (NormalizationBridge.canonical_admissible _ _ _ he)
    (by omega) hk
  intro j hj
  exact hmap j (by omega)

#print axioms physical_successor_avoids_trap
#print axioms same_selected_F_E_avoids_trap
end Direct196Overflow.AZeroActualFETrap
