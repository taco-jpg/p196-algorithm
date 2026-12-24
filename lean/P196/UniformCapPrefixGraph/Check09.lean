import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_09_bool : kindBlockB 72 8=true := by
  decide +kernel

theorem checked_09 : ∀ k : Fin 8, KindChecked (kindAt (72+k.val)) :=
  kindBlockB_sound 72 8 checked_09_bool

#print axioms checked_09
end N76UniformCapPrefixGraph.Six
