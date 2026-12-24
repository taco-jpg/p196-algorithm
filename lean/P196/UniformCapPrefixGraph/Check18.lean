import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_18_bool : kindBlockB 144 8=true := by
  decide +kernel

theorem checked_18 : ∀ k : Fin 8, KindChecked (kindAt (144+k.val)) :=
  kindBlockB_sound 144 8 checked_18_bool

#print axioms checked_18
end N76UniformCapPrefixGraph.Six
