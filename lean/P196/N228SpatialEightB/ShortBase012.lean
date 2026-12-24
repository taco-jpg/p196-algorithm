import P196.N228SpatialEightB.BaseData

/-! Kernel-checked exact short-cap calculations at the four representative
cuts. These checks use full physical acceptance at each attempted edge.
The actual-cap necessity adapter is in BaseCheck. -/
namespace N228SpatialEightB
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem short_zero_check : ∀ s : Fin 4,
    rightRunB 8 0 s.val []=false := by
  decide +kernel

theorem short_one_check : ∀ (s : Fin 4) (a : Fin 19),
    rightRunB 8 0 s.val [a.val]=false := by
  decide +kernel

theorem short_two_check : ∀ (s : Fin 4) (a b : Fin 19),
    rightRunB 8 0 s.val [a.val,b.val]=false := by
  decide +kernel

#print axioms short_zero_check
#print axioms short_one_check
#print axioms short_two_check
end N228SpatialEightB
