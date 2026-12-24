import P196.PeriodicCapReturn.RightRootTwentyThree.Data

/-! Twenty-three new local prefix checks, using the existing narrower domains.
No old sixteen-edge decision or native full-root interval is recomputed. -/
namespace PeriodicCapReturn.RightRootTwentyThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

private theorem phase0 : phaseCheck 1 0=true := by decide +kernel
#check phase0

private theorem phase1 : phaseCheck 1 1=true := by decide +kernel
#check phase1

private theorem phase2 : phaseCheck 1 2=true := by decide +kernel
#check phase2

private theorem phase3 : phaseCheck 1 3=true := by decide +kernel
#check phase3

private theorem phase4 : phaseCheck 1 4=true := by decide +kernel
#check phase4

private theorem phase5 : phaseCheck 1 5=true := by decide +kernel
#check phase5

private theorem phase6 : phaseCheck 1 6=true := by decide +kernel
#check phase6

private theorem phase7 : phaseCheck 1 7=true := by decide +kernel
#check phase7

private theorem phase8 : phaseCheck 1 8=true := by decide +kernel
#check phase8

private theorem phase9 : phaseCheck 1 9=true := by decide +kernel
#check phase9

private theorem phase10 : phaseCheck 1 10=true := by decide +kernel
#check phase10

private theorem phase11 : phaseCheck 1 11=true := by decide +kernel
#check phase11

private theorem phase12 : phaseCheck 1 12=true := by decide +kernel
#check phase12

private theorem phase13 : phaseCheck 1 13=true := by decide +kernel
#check phase13

private theorem phase14 : phaseCheck 1 14=true := by decide +kernel
#check phase14

private theorem phase15 : phaseCheck 1 15=true := by decide +kernel
#check phase15

private theorem phase16 : phaseCheck 1 16=true := by decide +kernel
#check phase16

private theorem phase17 : phaseCheck 1 17=true := by decide +kernel
#check phase17

private theorem phase18 : phaseCheck 1 18=true := by decide +kernel
#check phase18

private theorem phase19 : phaseCheck 1 19=true := by decide +kernel
#check phase19

private theorem phase20 : phaseCheck 1 20=true := by decide +kernel
#check phase20

private theorem phase21 : phaseCheck 1 21=true := by decide +kernel
#check phase21

private theorem phase22 : phaseCheck 1 22=true := by decide +kernel
#check phase22

theorem cut1_checked (t : Fin 23) : phaseCheck 1 t.val=true := by
  have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 ∨ t.val=3 ∨ t.val=4 ∨ t.val=5 ∨ t.val=6 ∨ t.val=7 ∨ t.val=8 ∨ t.val=9 ∨ t.val=10 ∨ t.val=11 ∨ t.val=12 ∨ t.val=13 ∨ t.val=14 ∨ t.val=15 ∨ t.val=16 ∨ t.val=17 ∨ t.val=18 ∨ t.val=19 ∨ t.val=20 ∨ t.val=21 ∨ t.val=22 := by omega
  rcases ht with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht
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
  · rw [ht]; exact phase16
  · rw [ht]; exact phase17
  · rw [ht]; exact phase18
  · rw [ht]; exact phase19
  · rw [ht]; exact phase20
  · rw [ht]; exact phase21
  · rw [ht]; exact phase22
#print axioms cut1_checked
end PeriodicCapReturn.RightRootTwentyThree
