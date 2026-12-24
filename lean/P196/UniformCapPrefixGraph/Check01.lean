import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_01_bool : kindBlockB 8 8=true := by
  decide +kernel

theorem checked_01 : ∀ k : Fin 8, KindChecked (kindAt (8+k.val)) :=
  kindBlockB_sound 8 8 checked_01_bool

#print axioms checked_01
end N76UniformCapPrefixGraph.Six
