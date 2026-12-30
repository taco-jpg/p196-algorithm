import P196.W20ScalarT240.Terminal53ResidualFirstLeaf

/-! Incremental fixed-x reconstruction of the original residual certificate.
Exactly nineteen literal w instances are checked for(53,10,4,x=0).
The successful w=0 object is reused; residual/cover definitions are imported
unchanged from that object. No transition census or feasibility converse. -/
namespace W20ScalarT240.Outer53ResidualCover
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem literal_53_10_4_0_0 : coverB 53 10 4 0 0=true := by
  exact first_closed_leaf

#print axioms literal_53_10_4_0_0

private theorem literal_53_10_4_0_1 : coverB 53 10 4 0 1=true := by
  decide +kernel

#print axioms literal_53_10_4_0_1

private theorem literal_53_10_4_0_2 : coverB 53 10 4 0 2=true := by
  decide +kernel

#print axioms literal_53_10_4_0_2

private theorem literal_53_10_4_0_3 : coverB 53 10 4 0 3=true := by
  decide +kernel

#print axioms literal_53_10_4_0_3

private theorem literal_53_10_4_0_4 : coverB 53 10 4 0 4=true := by
  decide +kernel

#print axioms literal_53_10_4_0_4

private theorem literal_53_10_4_0_5 : coverB 53 10 4 0 5=true := by
  decide +kernel

#print axioms literal_53_10_4_0_5

private theorem literal_53_10_4_0_6 : coverB 53 10 4 0 6=true := by
  decide +kernel

#print axioms literal_53_10_4_0_6

private theorem literal_53_10_4_0_7 : coverB 53 10 4 0 7=true := by
  decide +kernel

#print axioms literal_53_10_4_0_7

private theorem literal_53_10_4_0_8 : coverB 53 10 4 0 8=true := by
  decide +kernel

#print axioms literal_53_10_4_0_8

private theorem literal_53_10_4_0_9 : coverB 53 10 4 0 9=true := by
  decide +kernel

#print axioms literal_53_10_4_0_9

private theorem literal_53_10_4_0_10 : coverB 53 10 4 0 10=true := by
  decide +kernel

#print axioms literal_53_10_4_0_10

private theorem literal_53_10_4_0_11 : coverB 53 10 4 0 11=true := by
  decide +kernel

#print axioms literal_53_10_4_0_11

private theorem literal_53_10_4_0_12 : coverB 53 10 4 0 12=true := by
  decide +kernel

#print axioms literal_53_10_4_0_12

private theorem literal_53_10_4_0_13 : coverB 53 10 4 0 13=true := by
  decide +kernel

#print axioms literal_53_10_4_0_13

private theorem literal_53_10_4_0_14 : coverB 53 10 4 0 14=true := by
  decide +kernel

#print axioms literal_53_10_4_0_14

private theorem literal_53_10_4_0_15 : coverB 53 10 4 0 15=true := by
  decide +kernel

#print axioms literal_53_10_4_0_15

private theorem literal_53_10_4_0_16 : coverB 53 10 4 0 16=true := by
  decide +kernel

#print axioms literal_53_10_4_0_16

private theorem literal_53_10_4_0_17 : coverB 53 10 4 0 17=true := by
  decide +kernel

#print axioms literal_53_10_4_0_17

private theorem literal_53_10_4_0_18 : coverB 53 10 4 0 18=true := by
  decide +kernel

#print axioms literal_53_10_4_0_18

theorem check_53_10_4_x0 : ∀ w : Fin 19,
    coverB 53 10 4 0 w.val=true := by
  intro w
  have hw := w.isLt
  have hc : w.val=0 ∨ w.val=1 ∨ w.val=2 ∨ w.val=3 ∨ w.val=4 ∨ w.val=5 ∨ w.val=6 ∨ w.val=7 ∨ w.val=8 ∨ w.val=9 ∨ w.val=10 ∨ w.val=11 ∨ w.val=12 ∨ w.val=13 ∨ w.val=14 ∨ w.val=15 ∨ w.val=16 ∨ w.val=17 ∨ w.val=18 := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · simpa only [h0] using literal_53_10_4_0_0
  · simpa only [h1] using literal_53_10_4_0_1
  · simpa only [h2] using literal_53_10_4_0_2
  · simpa only [h3] using literal_53_10_4_0_3
  · simpa only [h4] using literal_53_10_4_0_4
  · simpa only [h5] using literal_53_10_4_0_5
  · simpa only [h6] using literal_53_10_4_0_6
  · simpa only [h7] using literal_53_10_4_0_7
  · simpa only [h8] using literal_53_10_4_0_8
  · simpa only [h9] using literal_53_10_4_0_9
  · simpa only [h10] using literal_53_10_4_0_10
  · simpa only [h11] using literal_53_10_4_0_11
  · simpa only [h12] using literal_53_10_4_0_12
  · simpa only [h13] using literal_53_10_4_0_13
  · simpa only [h14] using literal_53_10_4_0_14
  · simpa only [h15] using literal_53_10_4_0_15
  · simpa only [h16] using literal_53_10_4_0_16
  · simpa only [h17] using literal_53_10_4_0_17
  · simpa only [h18] using literal_53_10_4_0_18

#print axioms check_53_10_4_x0
end W20ScalarT240.Outer53ResidualCover
