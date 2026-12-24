import P196.N228SpatialEightB.BaseData

/-! One first-coefficient slice of the unchanged complete-acceptance check.
All 19 * 19 values of the other coefficients are included. -/
namespace N228SpatialEightB.ShortBases.Chunks.Width3Cut0
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem first06_checked :
    (List.range 19).all (fun b => (List.range 19).all (fun c =>
      decide (rightRunB 8 0 0 [6,b,c]=false)))=true := by
  decide +kernel

theorem first06_fin (b c : Fin 19) :
    rightRunB 8 0 0 [6,b.val,c.val]=false := by
  have hb := List.all_eq_true.mp first06_checked b.val
    (List.mem_range.mpr b.isLt)
  exact of_decide_eq_true
    (List.all_eq_true.mp hb c.val (List.mem_range.mpr c.isLt))

#print axioms first06_checked
#print axioms first06_fin
end N228SpatialEightB.ShortBases.Chunks.Width3Cut0
