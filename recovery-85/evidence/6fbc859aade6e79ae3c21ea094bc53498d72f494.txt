import P196.OriginalMotifRightPadding

namespace OriginalMotifRightPaddingImportedPublicTypes

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifRightPadding

set_option autoImplicit false
set_option Elab.async false

example : ∀ (a : Frame),
    Frame :=
  P196.OriginalMotifRightPadding.rightPad

example : ∀ (a : Frame) (k : Nat),
    (rightPad a).word k = a.word (k + 1) :=
  P196.OriginalMotifRightPadding.rightPad_word

example : ∀ {a b : Frame} (e : MotifEdge a b),
    MotifEdge (rightPad a) (rightPad b) :=
  P196.OriginalMotifRightPadding.rightPadEdge

example : ∀ (a : Frame),
    centralDefect (rightPad a) =
      (10 : Int) ^ a.motif.length * centralDefect a :=
  P196.OriginalMotifRightPadding.centralDefect_rightPad

example : ∀ (a : Frame),
    (10 : Int) ^ a.right.length * centralDefect (rightPad a) =
      (10 : Int) ^ (rightPad a).right.length * centralDefect a :=
  P196.OriginalMotifRightPadding.rightPad_normalized_defect

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9])
    (hDefect : centralDefect (f 0) ≠ 0),
    ∃ (g : Nat → Frame)
      (v : ∀ j, j < p → MotifEdge (g j) (g (j + 1))),
      g p = g 0 ∧
      (∀ j, g j = rightPad (f j)) ∧
      (∀ j (hj : j < p),
        (v j hj).overflow = (e j hj).overflow ∧
        (v j hj).port = (e j hj).port ∧
        (v j hj).finish = (e j hj).finish ∧
        (v j hj).outLeft = (e j hj).outLeft ∧
        (v j hj).outMotif = (e j hj).outMotif ∧
        (v j hj).bridge = (e j hj).bridge ∧
        (v j hj).added = (e j hj).added ∧
        (v j hj).leftAdded = (e j hj).leftAdded ∧
        (v j hj).rightAdded = (e j hj).rightAdded) ∧
      centralDefect (g 0) ≠ centralDefect (f 0) :=
  P196.OriginalMotifRightPadding.returned_nine_padding_nonunique

#print axioms P196.OriginalMotifRightPadding.rightPad
#print axioms P196.OriginalMotifRightPadding.rightPad_word
#print axioms P196.OriginalMotifRightPadding.rightPadEdge
#print axioms P196.OriginalMotifRightPadding.centralDefect_rightPad
#print axioms P196.OriginalMotifRightPadding.rightPad_normalized_defect
#print axioms P196.OriginalMotifRightPadding.returned_nine_padding_nonunique

end OriginalMotifRightPaddingImportedPublicTypes
