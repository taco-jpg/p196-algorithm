import P196.W20ScalarT240.Terminal53ResidualHeavyV0

/-! A literal reconstruction of the original heavy cover (53,10,4,9,0).
The successful v=0 object is reused. Each remaining exact twenty-edge
sub-obligation is checked separately, then the original final conjunction
implies the unchanged coverB statement. No sixteen-edge value is assumed. -/
namespace W20ScalarT240.Outer53ResidualCover
open CyclicPrefixPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem cover_of_twenty_false (t y z x w : Nat)
    (ha : ∀ v : Fin 19, cyclicPrefixChainB 20 t [12,y,z,x,w,v.val]=false) :
    coverB t y z x w=true := by
  have hh : (List.range 19).all
      (fun v => !(cyclicPrefixChainB 20 t [12,y,z,x,w,v]))=true := by
    apply List.all_eq_true.mpr
    intro v hv
    rw [ha ⟨v,List.mem_range.mp hv⟩]
    rfl
  simp [coverB,hh]

#print axioms cover_of_twenty_false

private theorem heavy_v1 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,1]=false := by
  decide +kernel

#print axioms heavy_v1

private theorem heavy_v2 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,2]=false := by
  decide +kernel

#print axioms heavy_v2

private theorem heavy_v3 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,3]=false := by
  decide +kernel

#print axioms heavy_v3

private theorem heavy_v4 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,4]=false := by
  decide +kernel

#print axioms heavy_v4

private theorem heavy_v5 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,5]=false := by
  decide +kernel

#print axioms heavy_v5

private theorem heavy_v6 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,6]=false := by
  decide +kernel

#print axioms heavy_v6

private theorem heavy_v7 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,7]=false := by
  decide +kernel

#print axioms heavy_v7

private theorem heavy_v8 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,8]=false := by
  decide +kernel

#print axioms heavy_v8

private theorem heavy_v9 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,9]=false := by
  decide +kernel

#print axioms heavy_v9

private theorem heavy_v10 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,10]=false := by
  decide +kernel

#print axioms heavy_v10

private theorem heavy_v11 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,11]=false := by
  decide +kernel

#print axioms heavy_v11

private theorem heavy_v12 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,12]=false := by
  decide +kernel

#print axioms heavy_v12

private theorem heavy_v13 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,13]=false := by
  decide +kernel

#print axioms heavy_v13

private theorem heavy_v14 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,14]=false := by
  decide +kernel

#print axioms heavy_v14

private theorem heavy_v15 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,15]=false := by
  decide +kernel

#print axioms heavy_v15

private theorem heavy_v16 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,16]=false := by
  decide +kernel

#print axioms heavy_v16

private theorem heavy_v17 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,17]=false := by
  decide +kernel

#print axioms heavy_v17

private theorem heavy_v18 :
    cyclicPrefixChainB 20 53 [12,10,4,9,0,18]=false := by
  decide +kernel

#print axioms heavy_v18

theorem heavy_53_10_4_9_0_all :
    ∀ v : Fin 19, cyclicPrefixChainB 20 53 [12,10,4,9,0,v.val]=false := by
  intro v
  have hv := v.isLt
  have hc : v.val=0 ∨ v.val=1 ∨ v.val=2 ∨ v.val=3 ∨ v.val=4 ∨ v.val=5 ∨ v.val=6 ∨ v.val=7 ∨ v.val=8 ∨ v.val=9 ∨ v.val=10 ∨ v.val=11 ∨ v.val=12 ∨ v.val=13 ∨ v.val=14 ∨ v.val=15 ∨ v.val=16 ∨ v.val=17 ∨ v.val=18 := by omega
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · simpa only [h0] using heavy_53_10_4_9_0_v0
  · simpa only [h1] using heavy_v1
  · simpa only [h2] using heavy_v2
  · simpa only [h3] using heavy_v3
  · simpa only [h4] using heavy_v4
  · simpa only [h5] using heavy_v5
  · simpa only [h6] using heavy_v6
  · simpa only [h7] using heavy_v7
  · simpa only [h8] using heavy_v8
  · simpa only [h9] using heavy_v9
  · simpa only [h10] using heavy_v10
  · simpa only [h11] using heavy_v11
  · simpa only [h12] using heavy_v12
  · simpa only [h13] using heavy_v13
  · simpa only [h14] using heavy_v14
  · simpa only [h15] using heavy_v15
  · simpa only [h16] using heavy_v16
  · simpa only [h17] using heavy_v17
  · simpa only [h18] using heavy_v18

theorem heavy_53_10_4_9_0_cover : coverB 53 10 4 9 0=true :=
  cover_of_twenty_false 53 10 4 9 0 heavy_53_10_4_9_0_all

#print axioms heavy_53_10_4_9_0_all
#print axioms heavy_53_10_4_9_0_cover
end W20ScalarT240.Outer53ResidualCover
