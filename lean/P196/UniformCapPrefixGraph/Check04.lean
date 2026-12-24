import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_04_bool : kindBlockB 32 8=true := by
  decide +kernel

theorem checked_04 : ∀ k : Fin 8, KindChecked (kindAt (32+k.val)) :=
  kindBlockB_sound 32 8 checked_04_bool

#print axioms checked_04
end N76UniformCapPrefixGraph.Six
