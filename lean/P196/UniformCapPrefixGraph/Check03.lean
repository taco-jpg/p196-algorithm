import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_03_bool : kindBlockB 24 8=true := by
  decide +kernel

theorem checked_03 : ∀ k : Fin 8, KindChecked (kindAt (24+k.val)) :=
  kindBlockB_sound 24 8 checked_03_bool

#print axioms checked_03
end N76UniformCapPrefixGraph.Six
