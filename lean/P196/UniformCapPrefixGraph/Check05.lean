import P196.UniformCapPrefixGraph.KindCore

namespace N76UniformCapPrefixGraph.Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem checked_05_bool : kindBlockB 40 8=true := by
  decide +kernel

theorem checked_05 : ∀ k : Fin 8, KindChecked (kindAt (40+k.val)) :=
  kindBlockB_sound 40 8 checked_05_bool

#print axioms checked_05
end N76UniformCapPrefixGraph.Six
