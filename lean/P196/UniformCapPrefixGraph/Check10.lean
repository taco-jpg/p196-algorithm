import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_10_bool : kindBlockB 80 8=true := by
  decide +kernel

theorem checked_10 : ∀ k : Fin 8, KindChecked (kindAt (80+k.val)) :=
  kindBlockB_sound 80 8 checked_10_bool

#print axioms checked_10
end N76UniformCapPrefixGraph.Six
