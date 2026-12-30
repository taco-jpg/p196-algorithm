import Lean

/-! SOURCE_ONLY_UNCOMPILED. Exact scalar port of the SAME selected D→E→F
history. D fifth13 forces sixth5 or14; the neutral fifth/far ports remain. -/
namespace Direct196Overflow.SelectedThirteenSixthPortScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem selected_thirteen_scalar_port
    (ds es ff fs df5 df6 ef5 ef6 ff5 ff6 : Nat)
    (dsBound : ds≤18)
    (bd5 : df5≤1) (bd6 : df6≤1)
    (be5 : ef5≤1) (be6 : ef6≤1)
    (bf5 : ff5≤1) (bf6 : ff6≤1)
    (df : df5=(ds+df6)/10)
    (de : es=(ds+1)%10+(13+df5)%10)
    (ef : ef5=(es+ef6)/10)
    (fFifth : ff=4+(4+ef5)%10)
    (fSixth : fs=es%10+(es+ef6)%10)
    (fReverse : ff5=(fs+ff6)/10)
    (selected : (ff+ff5)/10=1) :
    (ds=5 ∨ ds=14) ∧ es=9 ∧ ef5=1 ∧ ef6=1 ∧
    ff=9 ∧ fs=9 ∧ ff5=1 ∧ ff6=1 := by
  have esBound : es≤13 := by omega
  have forcedPorts : ef5=1 ∧ ff5=1 ∧ ff=9 := by omega
  have esLower : 9≤es := by omega
  have esNine : es=9 := by omega
  have nextPorts : ef6=1 ∧ fs=9 ∧ ff6=1 := by omega
  have sourceCases : ds=5 ∨ ds=14 := by
    by_cases low : ds<10
    · left
      omega
    · right
      omega
  omega

#print axioms selected_thirteen_scalar_port
end Direct196Overflow.SelectedThirteenSixthPortScalar
