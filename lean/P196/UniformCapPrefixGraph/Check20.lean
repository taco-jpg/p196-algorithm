import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_20_bool : kindBlockB 160 8=true := by
  decide +kernel

theorem checked_20 : ∀ k : Fin 8, KindChecked (kindAt (160+k.val)) :=
  kindBlockB_sound 160 8 checked_20_bool

#print axioms checked_20
end N76UniformCapPrefixGraph.Six
