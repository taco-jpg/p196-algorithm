import P196.UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineDeepHistory

namespace UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineDeepHistory
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open StationarySparseReference (Window)
open StationarySignal (Letter signal)
open StationaryMixedSevenSeventeenNineTenHistory (PriorProfiles)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 250000

example (s24 t24 lt24 t25 ls25 s26 ls26 s27 r28 lr28 p30 : Nat) : Prop :=
  @_root_.UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineDeepHistory.NineDeepProfiles s24 t24 lt24 t25 ls25 s26 ls26 s27 r28 lr28 p30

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
    origin (s+t+28)+6≤K ∧
      NineDeepProfiles
        (Fields.column (edge228 Q) (s+t+24) (K-6))
        (Fields.column (edge228 Q) (s+t+24) (K-7))
        (Fields.inlet (edge228 Q) (s+t+24) (K-7))
        (StationaryWall.prev (edge228 Q (s+t+25)) (K-6-origin (s+t+25)))
        (Fields.inlet (edge228 Q) (s+t+25) (K-6))
        (Fields.column (edge228 Q) (s+t+26) (K-6))
        (Fields.inlet (edge228 Q) (s+t+26) (K-6))
        (Fields.column (edge228 Q) (s+t+27) (K-6))
        (Fields.column (edge228 Q) (s+t+28) (K-5))
        (Fields.inlet (edge228 Q) (s+t+28) (K-5))
        (Fields.column (edge228 Q) (s+t+30) (K-4)) :=
  @_root_.UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineDeepHistory.letter_one_two_one_two_one_two_one_seventeen_nine_deep_history Q s n K h t hp hr word1 word2 word3 word4 word5 word6 word7 eleven

end UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineDeepHistory

#print axioms UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineDeepHistory.NineDeepProfiles
#print axioms UniformSixRelaxationProbe.StationaryMixedSevenSeventeenNineDeepHistory.letter_one_two_one_two_one_two_one_seventeen_nine_deep_history
