import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_02_bool : kindBlockB 16 8=true := by
  decide +kernel

theorem checked_02 : ∀ k : Fin 8, KindChecked (kindAt (16+k.val)) :=
  kindBlockB_sound 16 8 checked_02_bool

#print axioms checked_02
end N76UniformCapPrefixGraph.Six
