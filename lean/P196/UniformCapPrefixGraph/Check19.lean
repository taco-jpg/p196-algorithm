import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_19_bool : kindBlockB 152 8=true := by
  decide +kernel

theorem checked_19 : ∀ k : Fin 8, KindChecked (kindAt (152+k.val)) :=
  kindBlockB_sound 152 8 checked_19_bool

#print axioms checked_19
end N76UniformCapPrefixGraph.Six
