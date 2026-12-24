import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_11_bool : kindBlockB 88 8=true := by
  decide +kernel

theorem checked_11 : ∀ k : Fin 8, KindChecked (kindAt (88+k.val)) :=
  kindBlockB_sound 88 8 checked_11_bool

#print axioms checked_11
end N76UniformCapPrefixGraph.Six
