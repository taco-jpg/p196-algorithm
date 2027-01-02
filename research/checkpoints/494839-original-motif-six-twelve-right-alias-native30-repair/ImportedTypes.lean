import P196.OriginalMotifSixTwelveRightAlias

namespace OriginalMotifSixTwelveRightAliasImportedPublicTypes

open P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0),
    ∃ j, ∃ hj : j < p, (e j hj).overflow = 1 ∧
      (((f j).motif = [6] ∧ 15 ∈ (f j).right) ∨
       ((f j).motif = [12] ∧ 3 ∈ (f j).right)) :=
  @P196.OriginalMotifSixTwelveRightAlias.returned_scalar_nonzero_right_alias

#print axioms P196.OriginalMotifSixTwelveRightAlias.returned_scalar_nonzero_right_alias

end OriginalMotifSixTwelveRightAliasImportedPublicTypes
