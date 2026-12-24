import P196.NeutralNineCap.EightBulkWidthSixChoices

/-! Disjoint fixed-second-coefficient certificate for the one saved
width-six census. The original full physical step/run predicate is used.
Saved result: fd3ed178ecbb3ba1c837b6f6a9151f308e7c04cad386319f21fc68758b0fe0c1.
This block has b=17; the saved diagnostic contains18 roots here.
The implication retains every declared filter and checks the actual run.
-/
namespace NeutralNineCap.EightBulkWidthSixCertificate

open NeutralNineCap.EightBulkWidthSixDomain
open NeutralNineCap.EightBulkSmallCaps

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem checked_b17 :
    ∀ c : Fin 19, ∀ d : Fin 6, ∀ x : Fin 2,
      rootFilter 17 c.val (thirdChoice d) (penChoice x) →
      run 11 0 [0,17,c.val,thirdChoice d,penChoice x,4]=none := by
  unfold rootFilter
  decide +kernel

#print axioms checked_b17
end NeutralNineCap.EightBulkWidthSixCertificate
