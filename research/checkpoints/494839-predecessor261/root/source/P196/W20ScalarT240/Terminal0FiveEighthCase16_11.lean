import P196.W20ScalarT240.Terminal0FiveEighthDefinitions

namespace W20ScalarT240.Terminal0FiveEighth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem eighth_at_16_11 : ∀ w : Fin 19, ∀ a b c d e : Fin 2,
    EighthGate (16 : Fin 19) (11 : Fin 19) w a b c d e := by
  intro w
  have wb := w.isLt
  have cover : w.val=0 ∨ w.val=1 ∨ w.val=2 ∨ w.val=3 ∨ w.val=4 ∨ w.val=5 ∨ w.val=6 ∨ w.val=7 ∨ w.val=8 ∨ w.val=9 ∨ w.val=10 ∨ w.val=11 ∨ w.val=12 ∨ w.val=13 ∨ w.val=14 ∨ w.val=15 ∨ w.val=16 ∨ w.val=17 ∨ w.val=18 := by omega
  rcases cover with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have eq : w=(0 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (0 : Fin 19) a b c d e)
  · have eq : w=(1 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (1 : Fin 19) a b c d e)
  · have eq : w=(2 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (2 : Fin 19) a b c d e)
  · have eq : w=(3 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (3 : Fin 19) a b c d e)
  · have eq : w=(4 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (4 : Fin 19) a b c d e)
  · have eq : w=(5 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (5 : Fin 19) a b c d e)
  · have eq : w=(6 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (6 : Fin 19) a b c d e)
  · have eq : w=(7 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (7 : Fin 19) a b c d e)
  · have eq : w=(8 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (8 : Fin 19) a b c d e)
  · have eq : w=(9 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (9 : Fin 19) a b c d e)
  · have eq : w=(10 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (10 : Fin 19) a b c d e)
  · have eq : w=(11 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (11 : Fin 19) a b c d e)
  · have eq : w=(12 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (12 : Fin 19) a b c d e)
  · have eq : w=(13 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (13 : Fin 19) a b c d e)
  · have eq : w=(14 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (14 : Fin 19) a b c d e)
  · have eq : w=(15 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (15 : Fin 19) a b c d e)
  · have eq : w=(16 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (16 : Fin 19) a b c d e)
  · have eq : w=(17 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (17 : Fin 19) a b c d e)
  · have eq : w=(18 : Fin 19) := Fin.ext h
    subst w
    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate (16 : Fin 19) (11 : Fin 19) (18 : Fin 19) a b c d e)

#print axioms eighth_at_16_11
end W20ScalarT240.Terminal0FiveEighth
