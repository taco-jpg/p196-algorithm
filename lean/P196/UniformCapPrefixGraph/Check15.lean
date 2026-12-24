import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_15_bool : kindBlockB 120 8=true := by
  decide +kernel

theorem checked_15 : ∀ k : Fin 8, KindChecked (kindAt (120+k.val)) :=
  kindBlockB_sound 120 8 checked_15_bool

#print axioms checked_15
end N76UniformCapPrefixGraph.Six
