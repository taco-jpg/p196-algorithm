import Std

/-!
Local arithmetic for the normalized-center autonomous GFGF switch.
The source-linked physical trace and arbitrary-width carry insertion
are the mathematical argument in cycle-switch.md, not kernel-proved here.
Strict Lean4.19 and official kernel replay remain pending.
-/
namespace Opp9NormalizedCycleSwitch

set_option autoImplicit false

def revPad : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => (n%10)*10^k + revPad k (n/10)

def coreZ (k x : Nat) : Nat := x + revPad k x - 10^k
def grow (k x : Nat) : Nat := 10^(k+1)-1-coreZ k x
def flipFlat (k x : Nat) : Nat := 10^k-1-coreZ k x
def trimOneFlip (k x : Nat) : Nat :=
  10^(k-2)-1-(coreZ k x/10)%(10^(k-2))

theorem switchTable :
    grow 4 8438 = 93213 ∧
    flipFlat 5 93213 = 75547 ∧
    grow 5 75547 = 949895 ∧
    coreZ 6 949895 = 548844 ∧
    trimOneFlip 6 949895 = 5115 := by
  decide

theorem candidateCompanion :
    flipFlat 4 5115 = 9769 ∧
    grow 4 9769 = 90551 ∧
    flipFlat 5 90551 = 93939 ∧
    grow 5 93939 = 912121 ∧
    flipFlat 6 912121 = 966659 := by
  decide

theorem allFlipCube (x : Int) :
    (1-2*(1-2*(1-2*x)))%9 = (x+3)%9 := by
  omega

/-- Head8 forces FGFGF independent of either intervening high carry. -/
theorem forcedHeadGate (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    16 ≤ 16+a ∧ 16+a ≤ 17 ∧
    7 ≤ 16+a-9 ∧ 16+a-9 ≤ 8 ∧
    14 ≤ 2*(16+a-9)+b ∧ 2*(16+a-9)+b ≤ 17 ∧
    5 ≤ 2*(16+a-9)+b-9 ∧ 2*(16+a-9)+b-9 ≤ 8 := by
  omega

#print axioms switchTable
#print axioms candidateCompanion
#print axioms allFlipCube
#print axioms forcedHeadGate

end Opp9NormalizedCycleSwitch
