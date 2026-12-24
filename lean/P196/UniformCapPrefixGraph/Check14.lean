import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_14_bool : kindBlockB 112 8=true := by
  decide +kernel

theorem checked_14 : ∀ k : Fin 8, KindChecked (kindAt (112+k.val)) :=
  kindBlockB_sound 112 8 checked_14_bool

#print axioms checked_14
end N76UniformCapPrefixGraph.Six
