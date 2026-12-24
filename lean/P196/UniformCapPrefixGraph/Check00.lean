import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_00_bool : kindBlockB 0 8=true := by
  decide +kernel

theorem checked_00 : ∀ k : Fin 8, KindChecked (kindAt (0+k.val)) :=
  kindBlockB_sound 0 8 checked_00_bool

#print axioms checked_00
end N76UniformCapPrefixGraph.Six
