import P196.W20ScalarT240.Terminal73FourteenFourthFutureAlgebra

namespace W20ScalarT240.Terminal73FourteenClosed
open Terminal73FourteenFourthFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Only the nine values omitted by the retained interval theorem are checked.
The row definitions are reused; no former interval certificate is repeated. -/
private def OutsideGate (w : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  ((row75 w a b).getD 2 0+((row75 w a b).getD 3 0+c.val)/10)/10=1 →
  ((row80 w a b c d e f g).take 2=[17,3] ∨
    (row80 w a b c d e f g).take 2=[17,12]) → False

private theorem outside_0 : ∀ a b c d e f g : Fin 2,
    OutsideGate 0 a b c d e f g := by
  unfold OutsideGate
  decide +kernel

private theorem outside_1 : ∀ a b c d e f g : Fin 2,
    OutsideGate 1 a b c d e f g := by
  unfold OutsideGate
  decide +kernel

private theorem outside_2 : ∀ a b c d e f g : Fin 2,
    OutsideGate 2 a b c d e f g := by
  unfold OutsideGate
  decide +kernel

private theorem outside_3 : ∀ a b c d e f g : Fin 2,
    OutsideGate 3 a b c d e f g := by
  unfold OutsideGate
  decide +kernel

private theorem outside_4 : ∀ a b c d e f g : Fin 2,
    OutsideGate 4 a b c d e f g := by
  unfold OutsideGate
  decide +kernel

private theorem outside_15 : ∀ a b c d e f g : Fin 2,
    OutsideGate 15 a b c d e f g := by
  unfold OutsideGate
  decide +kernel

private theorem outside_16 : ∀ a b c d e f g : Fin 2,
    OutsideGate 16 a b c d e f g := by
  unfold OutsideGate
  decide +kernel

private theorem outside_17 : ∀ a b c d e f g : Fin 2,
    OutsideGate 17 a b c d e f g := by
  unfold OutsideGate
  decide +kernel

private theorem outside_18 : ∀ a b c d e f g : Fin 2,
    OutsideGate 18 a b c d e f g := by
  unfold OutsideGate
  decide +kernel

theorem fourth_range (w : Fin 19) (a b c d e f g : Fin 2)
    (cut75 : ((row75 w a b).getD 2 0+
      ((row75 w a b).getD 3 0+c.val)/10)/10=1)
    (pair : (row80 w a b c d e f g).take 2=[17,3] ∨
      (row80 w a b c d e f g).take 2=[17,12]) :
    5≤w.val ∧ w.val≤14 := by
  by_cases inside : 5≤w.val ∧ w.val≤14
  · exact inside
  · have bound := w.isLt
    have outside : w.val=0 ∨ w.val=1 ∨ w.val=2 ∨ w.val=3 ∨ w.val=4 ∨ w.val=15 ∨ w.val=16 ∨ w.val=17 ∨ w.val=18 := by omega
    rcases outside with h0 | h1 | h2 | h3 | h4 | h15 | h16 | h17 | h18
    · have ew : w=(0 : Fin 19) := Fin.ext h0
      subst w
      exact False.elim (outside_0 a b c d e f g cut75 pair)
    · have ew : w=(1 : Fin 19) := Fin.ext h1
      subst w
      exact False.elim (outside_1 a b c d e f g cut75 pair)
    · have ew : w=(2 : Fin 19) := Fin.ext h2
      subst w
      exact False.elim (outside_2 a b c d e f g cut75 pair)
    · have ew : w=(3 : Fin 19) := Fin.ext h3
      subst w
      exact False.elim (outside_3 a b c d e f g cut75 pair)
    · have ew : w=(4 : Fin 19) := Fin.ext h4
      subst w
      exact False.elim (outside_4 a b c d e f g cut75 pair)
    · have ew : w=(15 : Fin 19) := Fin.ext h15
      subst w
      exact False.elim (outside_15 a b c d e f g cut75 pair)
    · have ew : w=(16 : Fin 19) := Fin.ext h16
      subst w
      exact False.elim (outside_16 a b c d e f g cut75 pair)
    · have ew : w=(17 : Fin 19) := Fin.ext h17
      subst w
      exact False.elim (outside_17 a b c d e f g cut75 pair)
    · have ew : w=(18 : Fin 19) := Fin.ext h18
      subst w
      exact False.elim (outside_18 a b c d e f g cut75 pair)

#print axioms fourth_range
end W20ScalarT240.Terminal73FourteenClosed
