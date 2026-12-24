import P196.N228SpatialEightB.BaseData

namespace N228SpatialEightB.ShortBases
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem cut1_width3_all :
    (List.range 19).all (fun a => (List.range 19).all (fun b =>
      (List.range 19).all (fun c => decide (rightRunB 8 0 1 [a,b,c]=false))))=true := by
  decide +kernel

theorem cut1_width3_check : ∀ a b c : Fin 19,
    rightRunB 8 0 1 [a.val,b.val,c.val]=false := by
  intro a b c
  have h1 := List.all_eq_true.mp cut1_width3_all a.val (List.mem_range.mpr a.isLt)
  have h2 := List.all_eq_true.mp h1 b.val (List.mem_range.mpr b.isLt)
  exact of_decide_eq_true (List.all_eq_true.mp h2 c.val (List.mem_range.mpr c.isLt))

#print axioms cut1_width3_check
end N228SpatialEightB.ShortBases
