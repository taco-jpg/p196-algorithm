import P196.Actual196NongrowthAdjacency.PZeroAZeroFourthScalar
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthScalar
set_option autoImplicit false

example :
    ∀ (z r b c : Fin 2) (U : Fin 19) (x y w : Fin 2),
      ThreeStepTest z.val r.val b.val c.val U.val x.val y.val w.val →
      0<z.val+r.val+b.val+c.val ∧
      U.val=terminalFourth z.val r.val b.val c.val ∧
      x.val=terminalCut z.val r.val b.val c.val ∧
      y.val=middleCut z.val r.val b.val c.val ∧
      w.val=firstCut z.val r.val b.val c.val :=
  three_step_fourth_classifier

#print axioms three_step_fourth_classifier
