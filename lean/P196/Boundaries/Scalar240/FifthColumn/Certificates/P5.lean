import P196.Boundaries.Scalar240.FifthColumn.FifthFiniteData

/-! Each declaration checks one complete nineteen-value coefficient fiber.
The final theorem covers exactly the retained Fourth seed list at phase 5. -/
namespace W20ScalarT240.FifthCertificates.P5
set_option autoImplicit false
set_option maxHeartbeats 256000000
set_option maxRecDepth 20000
set_option Elab.async false

private theorem node_1482 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1482+w.val)=true := by decide +kernel

private theorem node_1483 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1483+w.val)=true := by decide +kernel

private theorem node_1484 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1484+w.val)=true := by decide +kernel

private theorem node_1487 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1487+w.val)=true := by decide +kernel

private theorem node_1488 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1488+w.val)=true := by decide +kernel

private theorem node_1489 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1489+w.val)=true := by decide +kernel

private theorem node_1521 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1521+w.val)=true := by decide +kernel

private theorem node_1522 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1522+w.val)=true := by decide +kernel

private theorem node_1524 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1524+w.val)=true := by decide +kernel

private theorem node_1526 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1526+w.val)=true := by decide +kernel

private theorem node_1527 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1527+w.val)=true := by decide +kernel

private theorem node_1528 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1528+w.val)=true := by decide +kernel

private theorem node_1529 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1529+w.val)=true := by decide +kernel

private theorem node_1567 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1567+w.val)=true := by decide +kernel

private theorem node_1568 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1568+w.val)=true := by decide +kernel

private theorem node_1569 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1569+w.val)=true := by decide +kernel

private theorem node_1570 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1570+w.val)=true := by decide +kernel

private theorem node_1572 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1572+w.val)=true := by decide +kernel

private theorem node_1607 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1607+w.val)=true := by decide +kernel

private theorem node_1608 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1608+w.val)=true := by decide +kernel

private theorem node_1610 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1610+w.val)=true := by decide +kernel

private theorem node_1612 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*1612+w.val)=true := by decide +kernel

private theorem node_3121 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*3121+w.val)=true := by decide +kernel

private theorem node_3122 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*3122+w.val)=true := by decide +kernel

private theorem node_3162 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*3162+w.val)=true := by decide +kernel

private theorem node_3163 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*3163+w.val)=true := by decide +kernel

private theorem node_3201 : ∀ w : Fin 19,
    fifthNodeCertified 5 (19*3201+w.val)=true := by decide +kernel

theorem seed_checked (a : Nat) (ha : a∈fourthDomain 8 5) :
    ∀ w : Fin 19, fifthNodeCertified 5 (19*a+w.val)=true := by
  change a∈[1482,1483,1484,1487,1488,1489,1521,1522,1524,1526,1527,1528,1529,1567,1568,1569,1570,1572,1607,1608,1610,1612,3121,3122,3162,3163,3201] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_1482
  · exact node_1483
  · exact node_1484
  · exact node_1487
  · exact node_1488
  · exact node_1489
  · exact node_1521
  · exact node_1522
  · exact node_1524
  · exact node_1526
  · exact node_1527
  · exact node_1528
  · exact node_1529
  · exact node_1567
  · exact node_1568
  · exact node_1569
  · exact node_1570
  · exact node_1572
  · exact node_1607
  · exact node_1608
  · exact node_1610
  · exact node_1612
  · exact node_3121
  · exact node_3122
  · exact node_3162
  · exact node_3163
  · exact node_3201

#print axioms seed_checked
end W20ScalarT240.FifthCertificates.P5
