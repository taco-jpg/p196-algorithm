import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_13_bool : kindBlockB 104 8=true := by
  decide +kernel

theorem checked_13 : ∀ k : Fin 8, KindChecked (kindAt (104+k.val)) :=
  kindBlockB_sound 104 8 checked_13_bool

#print axioms checked_13
end N76UniformCapPrefixGraph.Six
