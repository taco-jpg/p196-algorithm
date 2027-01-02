import P196.OriginalMotifSixTwelveAliasSeam

namespace OriginalMotifSixTwelveAliasSeamImportedPublicTypes

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifSixTwelveAliasSeam

set_option autoImplicit false
set_option Elab.async false

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]),
    (∀ j, j ≤ p → (f j).motif = [6] ∨ (f j).motif = [12]) ∧
    ∃ j, ∃ hj : j < p, ∃ A Y : List Nat, ∃ k : Nat,
      0 < k ∧ (e j hj).overflow = 1 ∧
      (((f j).motif = [6] ∧ (f (j + 1)).motif = [12] ∧
          (f j).left = (A ++ [15]) ++ motifPower [6] k ∧
          (f (j + 1)).left = Y ++ motifPower [12] k ∧
          PairPath (initial 1) (A ++ [15]) Y
            (⟨1,1,0,5,true⟩ : State)) ∨
       ((f j).motif = [12] ∧ (f (j + 1)).motif = [6] ∧
          (f j).left = (A ++ [3]) ++ motifPower [12] k ∧
          (f (j + 1)).left = Y ++ motifPower [6] k ∧
          PairPath (initial 1) (A ++ [3]) Y
            (⟨1,0,1,4,true⟩ : State))) :=
  @P196.OriginalMotifSixTwelveAliasSeam.returned_six_twelve_growth_alias

#print axioms P196.OriginalMotifSixTwelveAliasSeam.returned_six_twelve_growth_alias

end OriginalMotifSixTwelveAliasSeamImportedPublicTypes
