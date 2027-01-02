import P196.OriginalMotifNineGrowthCore

namespace OriginalMotifNineGrowthCoreImportedPublicTypes

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineGrowthCore

set_option autoImplicit false
set_option Elab.async false

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9])
    (hg : e.overflow = 1) (hbridge : e.bridge = [])
    (hcore : a.right.head? ≠ some 9),
    e.rightAdded = 0 :=
  @P196.OriginalMotifNineGrowthCore.nine_growth_core_right_gain_zero

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9])
    (j : Nat) (hj : j < p)
    (hg : (e j hj).overflow = 1)
    (hcore : (f j).right.head? ≠ some 9),
    (e j hj).added = 0 :=
  @P196.OriginalMotifNineGrowthCore.returned_nine_growth_core_gain_zero

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9])
    (j : Nat) (hj : j < p)
    (hcore : (f j).right.head? ≠ some 9)
    (hgain : 0 < (e j hj).added),
    (e j hj).overflow = 0 :=
  @P196.OriginalMotifNineGrowthCore.returned_nine_core_positive_gain_is_flat

#print axioms P196.OriginalMotifNineGrowthCore.nine_growth_core_right_gain_zero
#print axioms P196.OriginalMotifNineGrowthCore.returned_nine_growth_core_gain_zero
#print axioms P196.OriginalMotifNineGrowthCore.returned_nine_core_positive_gain_is_flat

end OriginalMotifNineGrowthCoreImportedPublicTypes
