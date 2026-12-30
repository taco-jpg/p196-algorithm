import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_4_4.Scalars

namespace N228ClosingPrefix87.Finite
open N228ClosingPrefix844.Finite
set_option Elab.async false
set_option maxHeartbeats 400000

theorem third_three_checked : ∀ s z : Fin 2, ∀ d : Fin 19, ∀ k : Fin 2,
    (d.val+(B z+A s/10)/10)%10+(B z+(d.val+k.val)/10)%10=3 →
    d.val=0 ∨ (d.val=9 ∧ k.val=1) := by decide +kernel

#print axioms third_three_checked
end N228ClosingPrefix87.Finite
