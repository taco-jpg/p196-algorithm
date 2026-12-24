import P196.N228SpatialEightB.ShortBases.Data

/-! Finite complete-acceptance base checks. Prefix-domain necessity
must be supplied by the independent physical graph certificate. -/
namespace N228SpatialEightB.ShortBases
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem cut2_width4_check :
    cut2Depth3.all (fun p => (List.range 19).all
      (fun z => decide (rightRunB 8 0 2 (p++[z])=false)))=true := by
  decide +kernel

theorem cut2_width5_check :
    cut2Depth4.all (fun p => (List.range 19).all
      (fun z => decide (rightRunB 8 0 2 (p++[z])=false)))=true := by
  decide +kernel

theorem cut2_width6_check :
    cut2Depth5.all (fun p => (List.range 19).all
      (fun z => decide (rightRunB 8 0 2 (p++[z])=false)))=true := by
  decide +kernel

theorem cut2_width7_check :
    cut2Depth6.all (fun p => (List.range 19).all
      (fun z => decide (rightRunB 8 0 2 (p++[z])=false)))=true := by
  decide +kernel

#print axioms cut2_width4_check
#print axioms cut2_width5_check
#print axioms cut2_width6_check
#print axioms cut2_width7_check
end N228SpatialEightB.ShortBases
