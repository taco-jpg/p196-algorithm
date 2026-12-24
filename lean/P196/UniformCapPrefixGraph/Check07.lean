import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_07_bool : kindBlockB 56 8=true := by
  decide +kernel

theorem checked_07 : ∀ k : Fin 8, KindChecked (kindAt (56+k.val)) :=
  kindBlockB_sound 56 8 checked_07_bool

#print axioms checked_07
end N76UniformCapPrefixGraph.Six
