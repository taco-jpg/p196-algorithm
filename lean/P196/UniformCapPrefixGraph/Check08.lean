import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_08_bool : kindBlockB 64 8=true := by
  decide +kernel

theorem checked_08 : ∀ k : Fin 8, KindChecked (kindAt (64+k.val)) :=
  kindBlockB_sound 64 8 checked_08_bool

#print axioms checked_08
end N76UniformCapPrefixGraph.Six
