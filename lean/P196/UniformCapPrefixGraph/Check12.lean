import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_12_bool : kindBlockB 96 8=true := by
  decide +kernel

theorem checked_12 : ∀ k : Fin 8, KindChecked (kindAt (96+k.val)) :=
  kindBlockB_sound 96 8 checked_12_bool

#print axioms checked_12
end N76UniformCapPrefixGraph.Six
