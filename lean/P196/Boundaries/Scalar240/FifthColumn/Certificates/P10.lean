import P196.Boundaries.Scalar240.FifthColumn.FifthFiniteData

/-! Each declaration checks one complete nineteen-value coefficient fiber.
The final theorem covers exactly the retained Fourth seed list at phase 10. -/
namespace W20ScalarT240.FifthCertificates.P10
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false

private theorem node_722 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*722+w.val)=true := by decide +kernel

private theorem node_723 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*723+w.val)=true := by decide +kernel

private theorem node_724 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*724+w.val)=true := by decide +kernel

private theorem node_728 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*728+w.val)=true := by decide +kernel

private theorem node_760 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*760+w.val)=true := by decide +kernel

private theorem node_762 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*762+w.val)=true := by decide +kernel

private theorem node_764 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*764+w.val)=true := by decide +kernel

private theorem node_765 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*765+w.val)=true := by decide +kernel

private theorem node_766 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*766+w.val)=true := by decide +kernel

private theorem node_767 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*767+w.val)=true := by decide +kernel

private theorem node_771 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*771+w.val)=true := by decide +kernel

private theorem node_804 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*804+w.val)=true := by decide +kernel

private theorem node_805 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*805+w.val)=true := by decide +kernel

private theorem node_806 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*806+w.val)=true := by decide +kernel

private theorem node_842 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*842+w.val)=true := by decide +kernel

private theorem node_844 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*844+w.val)=true := by decide +kernel

private theorem node_845 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*845+w.val)=true := by decide +kernel

private theorem node_851 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*851+w.val)=true := by decide +kernel

private theorem node_933 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*933+w.val)=true := by decide +kernel

private theorem node_935 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*935+w.val)=true := by decide +kernel

private theorem node_936 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*936+w.val)=true := by decide +kernel

private theorem node_937 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*937+w.val)=true := by decide +kernel

private theorem node_938 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*938+w.val)=true := by decide +kernel

private theorem node_940 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*940+w.val)=true := by decide +kernel

private theorem node_942 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*942+w.val)=true := by decide +kernel

private theorem node_944 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*944+w.val)=true := by decide +kernel

private theorem node_945 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*945+w.val)=true := by decide +kernel

private theorem node_946 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*946+w.val)=true := by decide +kernel

private theorem node_947 : ∀ w : Fin 19,
    fifthNodeCertified 10 (19*947+w.val)=true := by decide +kernel

theorem seed_checked (a : Nat) (ha : a∈fourthDomain 8 10) :
    ∀ w : Fin 19, fifthNodeCertified 10 (19*a+w.val)=true := by
  change a∈[722,723,724,728,760,762,764,765,766,767,771,804,805,806,842,844,845,851,933,935,936,937,938,940,942,944,945,946,947] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_722
  · exact node_723
  · exact node_724
  · exact node_728
  · exact node_760
  · exact node_762
  · exact node_764
  · exact node_765
  · exact node_766
  · exact node_767
  · exact node_771
  · exact node_804
  · exact node_805
  · exact node_806
  · exact node_842
  · exact node_844
  · exact node_845
  · exact node_851
  · exact node_933
  · exact node_935
  · exact node_936
  · exact node_937
  · exact node_938
  · exact node_940
  · exact node_942
  · exact node_944
  · exact node_945
  · exact node_946
  · exact node_947

#print axioms seed_checked
end W20ScalarT240.FifthCertificates.P10
