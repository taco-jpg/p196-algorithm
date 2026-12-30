import P196.UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineSixLateInletFiniteWindow

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open UniformSixRelaxationProbe
open StationarySparseReference (Window)
open StationarySignal (Letter signal)
set_option autoImplicit false
set_option Elab.async false

example
    {Q : Nat → List Nat} {s n K : Nat}
    (h : Window Q s n K) (t : Nat)
    (hp : (s+t)%6=1) (hr : t+41≤n+1)
    (word1 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+j.val) (K+2)=signal (1 : Letter) j.val)
    (word2 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+6+j.val) (K+2)=signal (2 : Letter) j.val)
    (word3 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+12+j.val) (K+2)=signal (1 : Letter) j.val)
    (word4 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+18+j.val) (K+2)=signal (2 : Letter) j.val)
    (word5 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+24+j.val) (K+2)=signal (1 : Letter) j.val)
    (word6 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+30+j.val) (K+2)=signal (2 : Letter) j.val)
    (word7 : ∀ j : Fin 6,
      Fields.column (edge228 Q) (s+t+36+j.val) (K+2)=signal (1 : Letter) j.val)
    (eleven : Fields.column (edge228 Q) (s+t+22) K=11) :
    Fields.column (edge228 Q) (s+t+28) (K-2)=17 →
    Fields.column (edge228 Q) (s+t+30) (K-3)=9 →
    Fields.column (edge228 Q) (s+t+24) (K-7)=6 →
    (Fields.inlet (edge228 Q) (s+t+30) (K-4)=1 ∨ n≤t+43) := by
  exact UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineSixLateInletFiniteWindow.letter_one_two_one_two_one_two_one_seventeen_nine_six_late_inlet_or_finite_window
    h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven

#print axioms UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineSixLateInletFiniteWindow.letter_one_two_one_two_one_two_one_seventeen_nine_six_late_inlet_or_finite_window
