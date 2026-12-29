import P196.W20ScalarT240.Terminal56SixSixteenTwelveHigh61Algebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveTenForwardAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveDeadSeventh
open Terminal56SixSixteenTwelveHigh61
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem six_excluded : ∀ a b c d e : Fin 2,
    ((row57 6 a b).getD 5 0+c.val)/10+
      ((row59 6 a b c d).getD 5 0+e.val)/10=1 → False := by
  decide +kernel

theorem nine_corner_excluded : ∀ b c d e f : Fin 2,
    (((row57 9 0 b).getD 5 0+c.val)/10=0 ∨
      ((row60 9 0 b c d e).getD 5 0+f.val)/10=0) → False := by
  decide +kernel

theorem one_excluded (a b c d e f k : Fin 2)
    (sum : ((row57 1 a b).getD 5 0+c.val)/10+
      ((row59 1 a b c d).getD 5 0+e.val)/10=1)
    (one : ((row61 1 a b c d e f).getD 4 0+k.val)/10=1) : False := by
  have selected := Terminal56SixSixteenTwelveTenForward.small_future 0 a b c d e f k sum one
  have impossible : (0 : Fin 2).val=1 := selected.1
  omega

#print axioms six_excluded
#print axioms nine_corner_excluded
#print axioms one_excluded
end W20ScalarT240.Terminal56SixSixteenTwelveDeadSeventh
