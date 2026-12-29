import Std

/-! Exact sixth-cell projection from the SAME length-eight prefix.
No new row census or independent suffix is introduced. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyFiveHighThreeSixthElevenPrefix

theorem sixth_eleven_from_take_eight
    (X T V : List Nat)
    (hX : X=5::9::10::11::10::T)
    (hTake : X.take 8=5::9::10::11::10::11::V) :
    ∃ Z, T=11::Z := by
  have hh : (5::9::10::11::10::T).take 8=5::9::10::11::10::11::V := by
    simpa only [hX] using hTake
  have h1 : (9::10::11::10::T).take 7=9::10::11::10::11::V := (List.cons.inj hh).2
  have h2 : (10::11::10::T).take 6=10::11::10::11::V := (List.cons.inj h1).2
  have h3 : (11::10::T).take 5=11::10::11::V := (List.cons.inj h2).2
  have h4 : (10::T).take 4=10::11::V := (List.cons.inj h3).2
  have h5 : T.take 3=11::V := (List.cons.inj h4).2
  cases T with
  | nil => cases h5
  | cons t Z =>
    have ht : t=11 := (List.cons.inj h5).1
    exact ⟨Z,by rw [ht]⟩

#print axioms sixth_eleven_from_take_eight
end PhaseTwentyFiveHighThreeSixthElevenPrefix
end UniformCapLeftTailDynamics
