import Actual714Bridge
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
theorem actual714_chunk000 : Lychrel196.orbit 196 20 = 70446464506 := by decide +kernel
#print axioms actual714_chunk000
theorem actual714_chunk020 : Lychrel196.orbit 70446464506 20 = 13305261530450734933 := by decide +kernel
#print axioms actual714_chunk020
theorem actual714_chunk040 : Lychrel196.orbit 13305261530450734933 20 = 96640091285774647759309104658 := by decide +kernel
#print axioms actual714_chunk040
theorem actual714_chunk060 : Lychrel196.orbit 96640091285774647759309104658 20 = 71233793175007298122189281057030833206 := by decide +kernel
#print axioms actual714_chunk060
theorem actual714_chunk080 : Lychrel196.orbit 71233793175007298122189281057030833206 20 = 44757771534490515617290699271561508443627774644 := by decide +kernel
#print axioms actual714_chunk080
theorem actual714_block000 : Lychrel196.orbit 196 100 = 44757771534490515617290699271561508443627774644 := by
  calc
    Lychrel196.orbit 196 100 = Lychrel196.orbit 70446464506 80 := by rw [←actual714_chunk000,←orbit_add_exact]
    _ = Lychrel196.orbit 13305261530450734933 60 := by rw [←actual714_chunk020,←orbit_add_exact]
    _ = Lychrel196.orbit 96640091285774647759309104658 40 := by rw [←actual714_chunk040,←orbit_add_exact]
    _ = Lychrel196.orbit 71233793175007298122189281057030833206 20 := by rw [←actual714_chunk060,←orbit_add_exact]
    _ = 44757771534490515617290699271561508443627774644 := actual714_chunk080
#print axioms actual714_block000
theorem actual714_at100 : Lychrel196.orbit 196 100 = 44757771534490515617290699271561508443627774644 := by
  exact actual714_block000
#print axioms actual714_at100
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
