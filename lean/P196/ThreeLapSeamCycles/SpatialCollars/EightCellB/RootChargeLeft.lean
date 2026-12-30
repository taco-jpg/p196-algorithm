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

theorem left226_width (R Z : List Nat)
    (h : Accept left226Frame (R++left226Word) (Z++left227Word)) : R.length=Z.length := by
  have hw := N76UniformCapAccounting.accepted_shape_width _ _ _ left226_shape h
  simp only [List.length_append, left226Word, left227Word,
    List.length_cons,List.length_nil] at hw
  omega

/-- The complete physical edge retains both actual normalization exits. -/
theorem left226_charge (R Z : List Nat)
    (h : Accept left226Frame (R++left226Word) (Z++left227Word)) :
    alternatingSum Z%11=(5-2*paritySign R.length)%11 := by
  have hb : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append_left left226Word hx)
  have he := left226Tile.left_exit R 0 hb (by decide)
  change exitCarry (R++left226Word) 0=0 at he
  have hcB : exitCarry (R++left226Word).reverse 1≤1 :=
    exit_bound _ _ (by decide) (by simpa only [bounded,List.mem_reverse] using h.1)
  have hcCases : exitCarry (R++left226Word).reverse 1=0 ∨ exitCarry (R++left226Word).reverse 1=1 := by omega
  rcases hcCases with hc0 | hc0
  all_goals
    have hcNorm := hc0
    simp only [List.reverse_append] at hcNorm
    have hg : Geometry left226Frame
        (exitCarry (R++left226Word) left226Frame.lowIn)
        (exitCarry (R++left226Word).reverse left226Frame.highIn) := by
      simp [Geometry,lowPad,highPad,rightPad,left226Frame,he,hc0,hcNorm]
    have hc := frame_charge left226Frame (R++left226Word) (Z++left227Word) h hg
    change alternatingSum (Z++left227Word)%11 =
      (slope left226Frame (exitCarry (R++left226Word).reverse 1) *
        alternatingSum (R++left226Word) +
      offset left226Frame (R++left226Word).length
        (exitCarry (R++left226Word) 0) (exitCarry (R++left226Word).reverse 1))%11 at hc
    simp only [he,hc0] at hc
    rcases paritySign_cases R.length with hp | hp
    all_goals
      simp [slope,offset,lowPad,highPad,rightPad,left226Frame,
        left226Word,left227Word,alternatingSum_append,alternatingSum,
        paritySign_add,paritySign,hp] at hc ⊢
      all_goals omega

theorem left227_width (R Z : List Nat)
    (h : Accept left227Frame (R++left227Word) (Z++left228Word)) : R.length=Z.length := by
  have hw := N76UniformCapAccounting.accepted_shape_width _ _ _ left227_shape h
  simp only [List.length_append, left227Word, left228Word,
    List.length_cons,List.length_nil] at hw
  omega

/-- The complete physical edge retains both actual normalization exits. -/
theorem left227_charge (R Z : List Nat)
    (h : Accept left227Frame (R++left227Word) (Z++left228Word)) :
    alternatingSum Z%11=(-2*alternatingSum R+12-14*paritySign R.length)%11 := by
  have hb : bounded R := by
    intro x hx
    exact h.1 x (List.mem_append_left left227Word hx)
  have he := left227Tile.left_exit R 1 hb (by decide)
  change exitCarry (R++left227Word) 1=0 at he
  have hcB : exitCarry (R++left227Word).reverse 0≤1 :=
    exit_bound _ _ (by decide) (by simpa only [bounded,List.mem_reverse] using h.1)
  have hcCases : exitCarry (R++left227Word).reverse 0=0 ∨ exitCarry (R++left227Word).reverse 0=1 := by omega
  rcases hcCases with hc0 | hc0
  all_goals
    have hcNorm := hc0
    simp only [List.reverse_append] at hcNorm
    have hg : Geometry left227Frame
        (exitCarry (R++left227Word) left227Frame.lowIn)
        (exitCarry (R++left227Word).reverse left227Frame.highIn) := by
      simp [Geometry,lowPad,highPad,rightPad,left227Frame,he,hc0,hcNorm]
    have hc := frame_charge left227Frame (R++left227Word) (Z++left228Word) h hg
    change alternatingSum (Z++left228Word)%11 =
      (slope left227Frame (exitCarry (R++left227Word).reverse 0) *
        alternatingSum (R++left227Word) +
      offset left227Frame (R++left227Word).length
        (exitCarry (R++left227Word) 1) (exitCarry (R++left227Word).reverse 0))%11 at hc
    simp only [he,hc0] at hc
    rcases paritySign_cases R.length with hp | hp
    all_goals
      simp [slope,offset,lowPad,highPad,rightPad,left227Frame,
        left227Word,left228Word,alternatingSum_append,alternatingSum,
        paritySign_add,paritySign,hp] at hc ⊢
      all_goals
        have hguard := h.2.1
        simp [left227Frame,hc0,hcNorm] at hguard
      all_goals omega

theorem left_two_edge_root (A B C : List Nat)
    (h0 : Accept left226Frame (A++left226Word) (B++left227Word))
    (h1 : Accept left227Frame (B++left227Word) (C++left228Word)) :
    alternatingSum C%11=2+paritySign C.length := by
  have hl0 := left226_width A B h0
  have hl1 := left227_width B C h1
  have hc0 := left226_charge A B h0
  have hc1 := left227_charge B C h1
  rw [hl0,hl1] at hc0
  rw [hl1] at hc1
  rcases paritySign_cases C.length with hp | hp <;> rw [hp] at hc0 hc1 ⊢ <;> omega

#print axioms left_two_edge_root

end N228SpatialEightB.RootChargeLocal
