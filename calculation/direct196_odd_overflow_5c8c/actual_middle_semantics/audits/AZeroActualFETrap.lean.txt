import P196.Direct196Overflow.AZeroActualFETrap
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingPair
set_option autoImplicit false
set_option Elab.async false

example : ∀ (f e : Nat → Nat) (WF WE k : Nat)
    (_hf : Admissible WF f) (_he : Admissible WE e)
    (_hwidth : WF ≤ WE) (_hk : 2*k ≤ WF)
    (_hmap : ∀ j, j < WF → nextColumns f WF j = e j),
    ¬ Trapped (actualState WF f k) (actualState WE e k) :=
  @Direct196Overflow.AZeroActualFETrap.physical_successor_avoids_trap

example : ∀ (t L k : Nat) (f e : Nat → Nat)
    (_hf : Canonical (orbit 196 (t-2)) f (L-1))
    (_he : Canonical (orbit 196 (t-1)) e L)
    (_hmap : ∀ j, j < L →
      nextColumns (columnSum f (L-1)) (L-1) j = columnSum e L j)
    (_hk : 2*k ≤ L-1),
    ¬ Trapped (actualState (L-1) (columnSum f (L-1)) k)
      (actualState L (columnSum e L) k) :=
  @Direct196Overflow.AZeroActualFETrap.same_selected_F_E_avoids_trap

#print axioms Direct196Overflow.AZeroActualFETrap.physical_successor_avoids_trap
#print axioms Direct196Overflow.AZeroActualFETrap.same_selected_F_E_avoids_trap
