import P196.W20ScalarT240.Terminal49FiveTwoAlgebra
import P196.W20ScalarT240.Terminal53TwoFourthAlgebra

namespace W20ScalarT240.Terminal49ZeroNine
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def ZeroTrace (e f g h : Fin 2) : Prop :=
  Terminal49FiveTwo.row53 9 0 e f g h=[12,10,2,9] →
  e.val=0 ∧ g.val=0 ∧ h.val=0 ∧
  Terminal49FiveTwo.row51 9 0 e f=[6,4,5,10,9] ∧
  Terminal49FiveTwo.row52 9 0 e f g=[13,8,11,0,9]

private noncomputable instance (e f g h : Fin 2) :
    Decidable (ZeroTrace e f g h) := by
  unfold ZeroTrace
  infer_instance

private theorem zero_trace_checked : ∀ e f g h : Fin 2, ZeroTrace e f g h := by
  decide +kernel

theorem zero_trace (e f g h : Fin 2) : ZeroTrace e f g h :=
  zero_trace_checked e f g h

def HighNineFuture (b c d : Fin 2) : Prop :=
  ((Terminal53TwoFourth.row55 9 1 b).getD 3 0+c.val)/10=1 →
  (Terminal53TwoFourth.row55 9 1 b).take 3=[7,6,7] ∧
  (Terminal53TwoFourth.row56 9 1 b c).take 3=[14,12,15] ∧
  (Terminal53TwoFourth.row57 9 1 b c d).take 2=[8,9]

private noncomputable instance (b c d : Fin 2) :
    Decidable (HighNineFuture b c d) := by
  unfold HighNineFuture
  infer_instance

private theorem high_nine_future_checked : ∀ b c d : Fin 2, HighNineFuture b c d := by
  decide +kernel

theorem high_nine_future (b c d : Fin 2) : HighNineFuture b c d :=
  high_nine_future_checked b c d

#print axioms zero_trace
#print axioms high_nine_future
end W20ScalarT240.Terminal49ZeroNine
