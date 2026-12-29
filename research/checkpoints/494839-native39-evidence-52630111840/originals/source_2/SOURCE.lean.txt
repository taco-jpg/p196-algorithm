import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra

namespace W20ScalarT240.Terminal61FourteenSixSeven
open Terminal61EightHighFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- New exact-source refinement; the accepted broad classifier is reused
only for its row definitions, without replaying its certificate. -/
private theorem six_checked : ∀ a b c d : Fin 2,
    (row65 14 6 a b c d).take 3=[5,13,8] ∧
    ((row65 14 6 a b c d).getD 3 0∈[9,10,14] →
      a.val=0 ∧ c.val=0 ∧
      row62 14 6 a=[15,12,17,8,13] ∧
      row63 14 6 a b=[7,9,11,16,12] ∧
      row64 14 6 a b c=[15,9,3,14,5] ∧
      row65 14 6 a b c d=[5,13,8,10]) := by
  decide +kernel

private theorem seven_checked : ∀ a b c d : Fin 2,
    (row65 14 7 a b c d).take 3=[5,13,8] ∧
    (row65 14 7 a b c d).getD 3 0∉[9,10,14] := by
  decide +kernel

theorem third_eight (w x : Fin 19) (a b c d : Fin 2)
    (hw : w.val=14) (hx : x.val=6 ∨ x.val=7) :
    (row65 w x a b c d).take 3=[5,13,8] := by
  have ew : w=(14 : Fin 19) := Fin.ext hw
  subst w
  rcases hx with six | seven
  · have ex : x=(6 : Fin 19) := Fin.ext six
    subst x
    exact (six_checked a b c d).1
  · have ex : x=(7 : Fin 19) := Fin.ext seven
    subst x
    exact (seven_checked a b c d).1

theorem selected_future (w x : Fin 19) (a b c d : Fin 2)
    (hw : w.val=14) (hx : x.val=6 ∨ x.val=7)
    (future : (row65 w x a b c d).getD 3 0∈[9,10,14]) :
    x.val=6 ∧ a.val=0 ∧ c.val=0 ∧
      row62 w x a=[15,12,17,8,13] ∧
      row63 w x a b=[7,9,11,16,12] ∧
      row64 w x a b c=[15,9,3,14,5] ∧
      row65 w x a b c d=[5,13,8,10] := by
  have ew : w=(14 : Fin 19) := Fin.ext hw
  subst w
  rcases hx with six | seven
  · have ex : x=(6 : Fin 19) := Fin.ext six
    subst x
    exact ⟨rfl,(six_checked a b c d).2 future⟩
  · have ex : x=(7 : Fin 19) := Fin.ext seven
    subst x
    exact False.elim ((seven_checked a b c d).2 future)

#print axioms third_eight
#print axioms selected_future
end W20ScalarT240.Terminal61FourteenSixSeven
