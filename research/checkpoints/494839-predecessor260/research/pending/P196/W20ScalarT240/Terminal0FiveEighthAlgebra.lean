import P196.W20ScalarT240.Terminal0FiveEighthCase9_5
import P196.W20ScalarT240.Terminal0FiveEighthCase9_6
import P196.W20ScalarT240.Terminal0FiveEighthCase16_0
import P196.W20ScalarT240.Terminal0FiveEighthCase16_1
import P196.W20ScalarT240.Terminal0FiveEighthCase16_2
import P196.W20ScalarT240.Terminal0FiveEighthCase16_9
import P196.W20ScalarT240.Terminal0FiveEighthCase16_10
import P196.W20ScalarT240.Terminal0FiveEighthCase16_11
import P196.W20ScalarT240.Terminal0FiveEighthCase18_5
import P196.W20ScalarT240.Terminal0FiveEighthCase18_6
import P196.W20ScalarT240.Terminal0FiveEighthCase18_14
import P196.W20ScalarT240.Terminal0FiveEighthCase18_15

namespace W20ScalarT240.Terminal0FiveEighth
open Terminal0FiveSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem eighth_certificate (y z w : Fin 19) (a b c d e : Fin 2)
    (hy : y.val=9 ∨ y.val=16 ∨ y.val=18) (hz : SeventhResult y.val z.val) :
    EighthGate y z w a b c d e := by
  rcases hy with h | h | h
  · have eq : y=(9 : Fin 19) := Fin.ext h
    subst y
    have cover := hz.1 rfl
    rcases cover with h | h
    · have eq : z=(5 : Fin 19) := Fin.ext h
      subst z
      exact eighth_at_9_5 w a b c d e
    · have eq : z=(6 : Fin 19) := Fin.ext h
      subst z
      exact eighth_at_9_6 w a b c d e
  · have eq : y=(16 : Fin 19) := Fin.ext h
    subst y
    have cover := hz.2.1 rfl
    rcases cover with h | h | h | h | h | h
    · have eq : z=(0 : Fin 19) := Fin.ext h
      subst z
      exact eighth_at_16_0 w a b c d e
    · have eq : z=(1 : Fin 19) := Fin.ext h
      subst z
      exact eighth_at_16_1 w a b c d e
    · have eq : z=(2 : Fin 19) := Fin.ext h
      subst z
      exact eighth_at_16_2 w a b c d e
    · have eq : z=(9 : Fin 19) := Fin.ext h
      subst z
      exact eighth_at_16_9 w a b c d e
    · have eq : z=(10 : Fin 19) := Fin.ext h
      subst z
      exact eighth_at_16_10 w a b c d e
    · have eq : z=(11 : Fin 19) := Fin.ext h
      subst z
      exact eighth_at_16_11 w a b c d e
  · have eq : y=(18 : Fin 19) := Fin.ext h
    subst y
    have cover := hz.2.2 rfl
    rcases cover with h | h | h | h
    · have eq : z=(5 : Fin 19) := Fin.ext h
      subst z
      exact eighth_at_18_5 w a b c d e
    · have eq : z=(6 : Fin 19) := Fin.ext h
      subst z
      exact eighth_at_18_6 w a b c d e
    · have eq : z=(14 : Fin 19) := Fin.ext h
      subst z
      exact eighth_at_18_14 w a b c d e
    · have eq : z=(15 : Fin 19) := Fin.ext h
      subst z
      exact eighth_at_18_15 w a b c d e

#print axioms eighth_certificate
end W20ScalarT240.Terminal0FiveEighth
