import P196.Boundaries.Scalar240.FifthColumn.FifthFiniteData

/-! Each declaration checks one complete nineteen-value coefficient fiber.
The final theorem covers exactly the retained Fourth seed list at phase 9. -/
namespace W20ScalarT240.FifthCertificates.P9
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false

private theorem node_3790 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3790+w.val)=true := by decide +kernel

private theorem node_3791 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3791+w.val)=true := by decide +kernel

private theorem node_3793 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3793+w.val)=true := by decide +kernel

private theorem node_3809 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3809+w.val)=true := by decide +kernel

private theorem node_3810 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3810+w.val)=true := by decide +kernel

private theorem node_3811 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3811+w.val)=true := by decide +kernel

private theorem node_3812 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3812+w.val)=true := by decide +kernel

private theorem node_3813 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3813+w.val)=true := by decide +kernel

private theorem node_3815 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3815+w.val)=true := by decide +kernel

private theorem node_3831 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3831+w.val)=true := by decide +kernel

private theorem node_3832 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3832+w.val)=true := by decide +kernel

private theorem node_3850 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3850+w.val)=true := by decide +kernel

private theorem node_3851 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3851+w.val)=true := by decide +kernel

private theorem node_3852 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3852+w.val)=true := by decide +kernel

private theorem node_3855 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3855+w.val)=true := by decide +kernel

private theorem node_3895 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3895+w.val)=true := by decide +kernel

private theorem node_3896 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3896+w.val)=true := by decide +kernel

private theorem node_3897 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3897+w.val)=true := by decide +kernel

private theorem node_3898 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3898+w.val)=true := by decide +kernel

private theorem node_3899 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3899+w.val)=true := by decide +kernel

private theorem node_3900 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3900+w.val)=true := by decide +kernel

private theorem node_3901 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3901+w.val)=true := by decide +kernel

private theorem node_3902 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3902+w.val)=true := by decide +kernel

private theorem node_3904 : ∀ w : Fin 19,
    fifthNodeCertified 9 (19*3904+w.val)=true := by decide +kernel

theorem seed_checked (a : Nat) (ha : a∈fourthDomain 8 9) :
    ∀ w : Fin 19, fifthNodeCertified 9 (19*a+w.val)=true := by
  change a∈[3790,3791,3793,3809,3810,3811,3812,3813,3815,3831,3832,3850,3851,3852,3855,3895,3896,3897,3898,3899,3900,3901,3902,3904] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_3790
  · exact node_3791
  · exact node_3793
  · exact node_3809
  · exact node_3810
  · exact node_3811
  · exact node_3812
  · exact node_3813
  · exact node_3815
  · exact node_3831
  · exact node_3832
  · exact node_3850
  · exact node_3851
  · exact node_3852
  · exact node_3855
  · exact node_3895
  · exact node_3896
  · exact node_3897
  · exact node_3898
  · exact node_3899
  · exact node_3900
  · exact node_3901
  · exact node_3902
  · exact node_3904

#print axioms seed_checked
end W20ScalarT240.FifthCertificates.P9
