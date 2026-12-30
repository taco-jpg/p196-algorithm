import P196.ThreeLapSeamCycles.SpatialCollars.EightCellB.RootChargeData

namespace N228SpatialEightB.RootChargeLocal
open Agent2Exterior PaperMod11
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.AlternatingCharge
open PeriodicCapGluing
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem right226_width (R Z : List Nat)
    (h : Accept right226Frame (right226Word++R) (right227Word++Z)) : R.length=Z.length := by
  have hw := N76UniformCapAccounting.accepted_shape_width _ _ _ right226_shape h
  simp only [List.length_append, right226Word, right227Word,
    List.length_cons,List.length_nil] at hw
  omega

/-- The complete physical edge retains both actual normalization exits. -/
theorem right226_charge (R Z : List Nat)
    (h : Accept right226Frame (right226Word++R) (right227Word++Z)) :
    alternatingSum Z%11=(-paritySign R.length)%11 := by
  have hb : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append_right right226Word hx)
  have he := right226Tile.right_exit R 1 hb (by decide)
  change exitCarry (right226Word++R).reverse 1=1 at he
  have hcB : exitCarry (right226Word++R) 0≤1 := exit_bound _ _ (by decide) h.1
  have hcCases : exitCarry (right226Word++R) 0=0 ∨ exitCarry (right226Word++R) 0=1 := by omega
  rcases hcCases with hc0 | hc0
  all_goals
    have hcNorm := hc0
    simp only [List.reverse_append] at hcNorm
    have hg : Geometry right226Frame
        (exitCarry (right226Word++R) right226Frame.lowIn)
        (exitCarry (right226Word++R).reverse right226Frame.highIn) := by
      simp [Geometry,lowPad,highPad,rightPad,right226Frame,he,hc0,hcNorm]
    have hc := frame_charge right226Frame (right226Word++R) (right227Word++Z) h hg
    change alternatingSum (right227Word++Z)%11 =
      (slope right226Frame (exitCarry (right226Word++R).reverse 1) *
        alternatingSum (right226Word++R) +
      offset right226Frame (right226Word++R).length
        (exitCarry (right226Word++R) 0) (exitCarry (right226Word++R).reverse 1))%11 at hc
    simp only [he,hc0] at hc
    rcases paritySign_cases R.length with hp | hp
    all_goals
      simp [slope,offset,lowPad,highPad,rightPad,right226Frame,
        right226Word,right227Word,alternatingSum_append,alternatingSum,
        paritySign_add,paritySign,hp] at hc ⊢
      all_goals omega

theorem right227_width (R Z : List Nat)
    (h : Accept right227Frame (right227Word++R) (right228Word++Z)) : R.length=Z.length := by
  have hw := N76UniformCapAccounting.accepted_shape_width _ _ _ right227_shape h
  simp only [List.length_append, right227Word, right228Word,
    List.length_cons,List.length_nil] at hw
  omega

/-- The complete physical edge retains both actual normalization exits. -/
theorem right227_charge (R Z : List Nat)
    (h : Accept right227Frame (right227Word++R) (right228Word++Z)) :
    alternatingSum Z%11=(-2*alternatingSum R+15-4*paritySign R.length)%11 := by
  have hb : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append_right right227Word hx)
  have he := right227Tile.right_exit R 0 hb (by decide)
  change exitCarry (right227Word++R).reverse 0=0 at he
  have hcB : exitCarry (right227Word++R) 0≤1 := exit_bound _ _ (by decide) h.1
  have hcCases : exitCarry (right227Word++R) 0=0 ∨ exitCarry (right227Word++R) 0=1 := by omega
  rcases hcCases with hc0 | hc0
  all_goals
    have hcNorm := hc0
    simp only [List.reverse_append] at hcNorm
    have hg : Geometry right227Frame
        (exitCarry (right227Word++R) right227Frame.lowIn)
        (exitCarry (right227Word++R).reverse right227Frame.highIn) := by
      simp [Geometry,lowPad,highPad,rightPad,right227Frame,he,hc0,hcNorm]
    have hc := frame_charge right227Frame (right227Word++R) (right228Word++Z) h hg
    change alternatingSum (right228Word++Z)%11 =
      (slope right227Frame (exitCarry (right227Word++R).reverse 0) *
        alternatingSum (right227Word++R) +
      offset right227Frame (right227Word++R).length
        (exitCarry (right227Word++R) 0) (exitCarry (right227Word++R).reverse 0))%11 at hc
    simp only [he,hc0] at hc
    rcases paritySign_cases R.length with hp | hp
    all_goals
      simp [slope,offset,lowPad,highPad,rightPad,right227Frame,
        right227Word,right228Word,alternatingSum_append,alternatingSum,
        paritySign_add,paritySign,hp] at hc ⊢
      all_goals omega

theorem right_two_edge_root (A B C : List Nat)
    (h0 : Accept right226Frame (right226Word++A) (right227Word++B))
    (h1 : Accept right227Frame (right227Word++B) (right228Word++C)) :
    alternatingSum C%11=4-2*paritySign C.length := by
  have hl0 := right226_width A B h0
  have hl1 := right227_width B C h1
  have hc0 := right226_charge A B h0
  have hc1 := right227_charge B C h1
  rw [hl0,hl1] at hc0
  rw [hl1] at hc1
  rcases paritySign_cases C.length with hp | hp <;> rw [hp] at hc0 hc1 ⊢ <;> omega

#print axioms right_two_edge_root

end N228SpatialEightB.RootChargeLocal
