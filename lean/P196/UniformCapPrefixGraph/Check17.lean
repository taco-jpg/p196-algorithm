import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_17_bool : kindBlockB 136 8=true := by
  decide +kernel

theorem checked_17 : ∀ k : Fin 8, KindChecked (kindAt (136+k.val)) :=
  kindBlockB_sound 136 8 checked_17_bool

#print axioms checked_17
end N76UniformCapPrefixGraph.Six
