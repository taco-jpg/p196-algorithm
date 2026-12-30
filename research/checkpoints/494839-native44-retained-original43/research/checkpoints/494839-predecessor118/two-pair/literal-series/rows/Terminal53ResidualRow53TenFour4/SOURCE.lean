import P196.W20ScalarT240.Terminal53ResidualFirstLeaf

/-! Incremental fixed-x reconstruction of one original residual certificate
from238990d8ac619d25cf8e1be7ff3a5a845d982a34. Exactly nineteen literal w
instances are proof obligations for(53,10,4,x=4). Definitions are
imported unchanged from the original successful first-leaf object.
No transition census, phase identification, or feasibility converse. -/
namespace W20ScalarT240.Outer53ResidualCover
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem literal_53_10_4_4_0 : coverB 53 10 4 4 0=true := by
  decide +kernel

#print axioms literal_53_10_4_4_0

private theorem literal_53_10_4_4_1 : coverB 53 10 4 4 1=true := by
  decide +kernel

#print axioms literal_53_10_4_4_1

private theorem literal_53_10_4_4_2 : coverB 53 10 4 4 2=true := by
  decide +kernel

#print axioms literal_53_10_4_4_2

private theorem literal_53_10_4_4_3 : coverB 53 10 4 4 3=true := by
  decide +kernel

#print axioms literal_53_10_4_4_3

private theorem literal_53_10_4_4_4 : coverB 53 10 4 4 4=true := by
  decide +kernel

#print axioms literal_53_10_4_4_4

private theorem literal_53_10_4_4_5 : coverB 53 10 4 4 5=true := by
  decide +kernel

#print axioms literal_53_10_4_4_5

private theorem literal_53_10_4_4_6 : coverB 53 10 4 4 6=true := by
  decide +kernel

#print axioms literal_53_10_4_4_6

private theorem literal_53_10_4_4_7 : coverB 53 10 4 4 7=true := by
  decide +kernel

#print axioms literal_53_10_4_4_7

private theorem literal_53_10_4_4_8 : coverB 53 10 4 4 8=true := by
  decide +kernel

#print axioms literal_53_10_4_4_8

private theorem literal_53_10_4_4_9 : coverB 53 10 4 4 9=true := by
  decide +kernel

#print axioms literal_53_10_4_4_9

private theorem literal_53_10_4_4_10 : coverB 53 10 4 4 10=true := by
  decide +kernel

#print axioms literal_53_10_4_4_10

private theorem literal_53_10_4_4_11 : coverB 53 10 4 4 11=true := by
  decide +kernel

#print axioms literal_53_10_4_4_11

private theorem literal_53_10_4_4_12 : coverB 53 10 4 4 12=true := by
  decide +kernel

#print axioms literal_53_10_4_4_12

private theorem literal_53_10_4_4_13 : coverB 53 10 4 4 13=true := by
  decide +kernel

#print axioms literal_53_10_4_4_13

private theorem literal_53_10_4_4_14 : coverB 53 10 4 4 14=true := by
  decide +kernel

#print axioms literal_53_10_4_4_14

private theorem literal_53_10_4_4_15 : coverB 53 10 4 4 15=true := by
  decide +kernel

#print axioms literal_53_10_4_4_15

private theorem literal_53_10_4_4_16 : coverB 53 10 4 4 16=true := by
  decide +kernel

#print axioms literal_53_10_4_4_16

private theorem literal_53_10_4_4_17 : coverB 53 10 4 4 17=true := by
  decide +kernel

#print axioms literal_53_10_4_4_17

private theorem literal_53_10_4_4_18 : coverB 53 10 4 4 18=true := by
  decide +kernel

#print axioms literal_53_10_4_4_18

theorem check_53_10_4_x4 : ∀ w : Fin 19,
    coverB 53 10 4 4 w.val=true := by
  intro w
  have hw := w.isLt
  have hc : w.val=0 ∨ w.val=1 ∨ w.val=2 ∨ w.val=3 ∨ w.val=4 ∨ w.val=5 ∨ w.val=6 ∨ w.val=7 ∨ w.val=8 ∨ w.val=9 ∨ w.val=10 ∨ w.val=11 ∨ w.val=12 ∨ w.val=13 ∨ w.val=14 ∨ w.val=15 ∨ w.val=16 ∨ w.val=17 ∨ w.val=18 := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · simpa only [h0] using literal_53_10_4_4_0
  · simpa only [h1] using literal_53_10_4_4_1
  · simpa only [h2] using literal_53_10_4_4_2
  · simpa only [h3] using literal_53_10_4_4_3
  · simpa only [h4] using literal_53_10_4_4_4
  · simpa only [h5] using literal_53_10_4_4_5
  · simpa only [h6] using literal_53_10_4_4_6
  · simpa only [h7] using literal_53_10_4_4_7
  · simpa only [h8] using literal_53_10_4_4_8
  · simpa only [h9] using literal_53_10_4_4_9
  · simpa only [h10] using literal_53_10_4_4_10
  · simpa only [h11] using literal_53_10_4_4_11
  · simpa only [h12] using literal_53_10_4_4_12
  · simpa only [h13] using literal_53_10_4_4_13
  · simpa only [h14] using literal_53_10_4_4_14
  · simpa only [h15] using literal_53_10_4_4_15
  · simpa only [h16] using literal_53_10_4_4_16
  · simpa only [h17] using literal_53_10_4_4_17
  · simpa only [h18] using literal_53_10_4_4_18

#print axioms check_53_10_4_x4
end W20ScalarT240.Outer53ResidualCover
