import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.RightRootSixteen.Data

/-! One cut, sixteen disjoint local prefix checks. Each phase before8
has722 bounded (x,y,b) inputs; each later phase has38 (x,b) inputs.
No complete cap word, native interval, or shorter temporal return is tested. -/
namespace PeriodicCapReturn.RightRootSixteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

private theorem phase0 : Backward 0 0 := by decide +kernel
#check phase0

private theorem phase1 : Backward 0 1 := by decide +kernel
#check phase1

private theorem phase2 : Backward 0 2 := by decide +kernel
#check phase2

private theorem phase3 : Backward 0 3 := by decide +kernel
#check phase3

private theorem phase4 : Backward 0 4 := by decide +kernel
#check phase4

private theorem phase5 : Backward 0 5 := by decide +kernel
#check phase5

private theorem phase6 : Backward 0 6 := by decide +kernel
#check phase6

private theorem phase7 : Backward 0 7 := by decide +kernel
#check phase7

private theorem phase8 : Backward 0 8 := by decide +kernel
#check phase8

private theorem phase9 : Backward 0 9 := by decide +kernel
#check phase9

private theorem phase10 : Backward 0 10 := by decide +kernel
#check phase10

private theorem phase11 : Backward 0 11 := by decide +kernel
#check phase11

private theorem phase12 : Backward 0 12 := by decide +kernel
#check phase12

private theorem phase13 : Backward 0 13 := by decide +kernel
#check phase13

private theorem phase14 : Backward 0 14 := by decide +kernel
#check phase14

private theorem phase15 : Backward 0 15 := by decide +kernel
#check phase15

theorem cut0_checked (t : Fin 16) : Backward 0 t.val := by
  have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 ∨ t.val=3 ∨ t.val=4 ∨ t.val=5 ∨ t.val=6 ∨ t.val=7 ∨ t.val=8 ∨ t.val=9 ∨ t.val=10 ∨ t.val=11 ∨ t.val=12 ∨ t.val=13 ∨ t.val=14 ∨ t.val=15 := by omega
  rcases ht with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht
  · rw [ht]; exact phase0
  · rw [ht]; exact phase1
  · rw [ht]; exact phase2
  · rw [ht]; exact phase3
  · rw [ht]; exact phase4
  · rw [ht]; exact phase5
  · rw [ht]; exact phase6
  · rw [ht]; exact phase7
  · rw [ht]; exact phase8
  · rw [ht]; exact phase9
  · rw [ht]; exact phase10
  · rw [ht]; exact phase11
  · rw [ht]; exact phase12
  · rw [ht]; exact phase13
  · rw [ht]; exact phase14
  · rw [ht]; exact phase15

#print axioms cut0_checked
end PeriodicCapReturn.RightRootSixteen
