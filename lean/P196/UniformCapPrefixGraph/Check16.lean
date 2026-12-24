import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_16_bool : kindBlockB 128 8=true := by
  decide +kernel

theorem checked_16 : ∀ k : Fin 8, KindChecked (kindAt (128+k.val)) :=
  kindBlockB_sound 128 8 checked_16_bool

#print axioms checked_16
end N76UniformCapPrefixGraph.Six
