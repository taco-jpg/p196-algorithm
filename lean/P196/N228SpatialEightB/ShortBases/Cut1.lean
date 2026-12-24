import P196.N228SpatialEightB.ShortBases.Data

/-! Finite complete-acceptance base checks. Prefix-domain necessity
must be supplied by the independent physical graph certificate. -/
namespace N228SpatialEightB.ShortBases
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem cut1_width4_check :
    cut1Depth3.all (fun p => (List.range 19).all
      (fun z => decide (rightRunB 8 0 1 (p++[z])=false)))=true := by
  decide +kernel

theorem cut1_width5_check :
    cut1Depth4.all (fun p => (List.range 19).all
      (fun z => decide (rightRunB 8 0 1 (p++[z])=false)))=true := by
  decide +kernel

theorem cut1_width6_check :
    cut1Depth5.all (fun p => (List.range 19).all
      (fun z => decide (rightRunB 8 0 1 (p++[z])=false)))=true := by
  decide +kernel

theorem cut1_width7_check :
    cut1Depth6.all (fun p => (List.range 19).all
      (fun z => decide (rightRunB 8 0 1 (p++[z])=false)))=true := by
  decide +kernel

#print axioms cut1_width4_check
#print axioms cut1_width5_check
#print axioms cut1_width6_check
#print axioms cut1_width7_check
end N228SpatialEightB.ShortBases
