import P196.W20ScalarT240.Terminal56SixSixteenTwelveHigh61Algebra
import P196.W20ScalarT240.Terminal57EightFifthAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveSmall61
open Terminal56SixSixteenTwelveHigh61
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem prefix60 : ∀ a b c : Fin 2, a.val+c.val=1 →
    (Terminal57EightFifth.row60 10 a b c).take 4=[11,14,10,7] := by
  decide +kernel

def smallSource (j : Fin 2) : Fin 19 :=
  if j.val=0 then 0 else 5

theorem zero_five_range : ∀ j a b c d e f : Fin 2,
    ((row57 (smallSource j) a b).getD 5 0+c.val)/10+
      ((row59 (smallSource j) a b c d).getD 5 0+e.val)/10=1 →
    (row61 (smallSource j) a b c d e f).getD 4 0∈[8,9,10] := by
  decide +kernel

#print axioms prefix60
#print axioms zero_five_range
end W20ScalarT240.Terminal56SixSixteenTwelveSmall61
