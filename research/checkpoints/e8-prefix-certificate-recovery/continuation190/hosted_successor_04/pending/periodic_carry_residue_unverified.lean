import P196.NeutralNineCap.EightBulkClockCarryBalance

/-! An exact residue obstruction for the SAME original E8 return.
The signed forcing contains the actual low/high scans; no independent
carry assignment, sign assumption, shorter clock, or missing cone margin
is introduced. fourPower n is the integer4^n, defined recursively.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkClockCarryCongruence
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkClockCarryBalance
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingClockCongruenceCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

/-- The positive integer4^n, without any finite clock evaluation. -/
def fourPower : Nat → Int
  | 0 => 1
  | n+1 => 4*fourPower n

private theorem fourPower_pos (n : Nat) : 0<fourPower n := by
  induction n with
  | zero => change (0:Int)<1; omega
  | succ n ih =>
    change 0<4*fourPower n
    omega

private theorem fourPower_gt_eighteen (n : Nat) (hn : 3≤n) :
    18<fourPower n := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        have hp := fourPower_pos n
        change 18<4*(4*(4*fourPower n))
        omega

private theorem blockKernel_multiple (n : Nat) (A : Nat → Int) :
    ∀ d, ∃ q : Int, blockKernel n A d=fourPower n*q := by
  induction n with
  | zero =>
    intro d
    refine ⟨A d,?_⟩
    simp only [blockKernel,fourPower,Int.one_mul]
  | succ n ih =>
    intro d
    obtain ⟨q0,h0⟩ := ih d
    obtain ⟨q1,h1⟩ := ih (d+1)
    obtain ⟨q2,h2⟩ := ih (d+2)
    refine ⟨q0+q1+q1+q2,?_⟩
    change 4*blockKernel n A d+8*blockKernel n A (d+1)+
      4*blockKernel n A (d+2)=
      (4*fourPower n)*(q0+q1+q1+q2)
    rw [h0,h1,h2]
    simp only [Int.mul_add,Int.mul_assoc]
    omega

private theorem actual_cell_bound
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (j : Nat) :
    cell (fullRow k R 0) j≤18 :=
  existingClockCongruenceCellBound (fullRow k R 0)
    (existingLocalColumnEdge k R hk h 0).1 j

private theorem balance_multiple
    (F a B M q : Int) (balance : F=a-B) (factor : B=M*q) :
    F+M*q=a := by
  omega

private theorem bounded_remainder
    (a : Nat) (ha : a≤18) (M : Int) (large : 18<M) :
    (a:Int)%M=(a:Int) :=
  Int.emod_eq_of_lt (by omega) (by omega)

/-- The complete original carry history determines the closed coefficient
modulo4^(76*k), retaining the original40*k spatial displacement. -/
theorem returning_whole_clock_carry_congruence
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (s : Nat → Nat) (d : Nat) (hd : 1≤d)
    (margin : ∀ b, b<76*k → ∀ i, i≤4 →
      d+2*(76*k-b)+1≤s (4*b+i) ∧
      s (4*b+i)≤(fullRow k R (4*b+i)).length)
    (crop : ∀ i, i<304*k →
      s (i+1)+(rightFrameAt i).targetLeft.length=s i) :
    s (304*k)+40*k=s 0 ∧
    accumulatedFlux k R 0 s (76*k) d % fourPower (76*k)=
      (cell (fullRow k R 0) (s (304*k)-d):Int) ∧
    accumulatedFlux k R 0 s (76*k) d % fourPower (76*k)≤18 := by
  have closed := returning_whole_clock_carry_balance
    k R hk h s d hd margin crop
  obtain ⟨q,hq⟩ := blockKernel_multiple (76*k)
    (fun a => (cell (fullRow k R 0) (s 0-a):Int)) d
  have exactBalance :
      accumulatedFlux k R 0 s (76*k) d+fourPower (76*k)*q=
        (cell (fullRow k R 0) (s (304*k)-d):Int) :=
    balance_multiple _ _ _ _ _ closed.2 hq
  have bound := actual_cell_bound k R hk h (s (304*k)-d)
  have large : 18<fourPower (76*k) :=
    fourPower_gt_eighteen (76*k) (by omega)
  have residue :
      accumulatedFlux k R 0 s (76*k) d % fourPower (76*k)=
        (cell (fullRow k R 0) (s (304*k)-d):Int) := by
    calc
      accumulatedFlux k R 0 s (76*k) d % fourPower (76*k)=
          (accumulatedFlux k R 0 s (76*k) d+
            fourPower (76*k)*q) % fourPower (76*k) :=
        (Int.add_mul_emod_self_left _ _ _).symm
      _=(cell (fullRow k R 0) (s (304*k)-d):Int) %
          fourPower (76*k) :=
        congrArg (fun z : Int => z % fourPower (76*k)) exactBalance
      _=(cell (fullRow k R 0) (s (304*k)-d):Int) :=
        bounded_remainder _ bound _ large
  refine ⟨closed.1,residue,?_⟩
  rw [residue]
  omega

/-- A residue above18 rejects the original return under its actual cone
and crop premises; arbitrary binary carry assignments are not substituted. -/
theorem returning_whole_clock_carry_residue_obstruction
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (s : Nat → Nat) (d : Nat) (hd : 1≤d)
    (margin : ∀ b, b<76*k → ∀ i, i≤4 →
      d+2*(76*k-b)+1≤s (4*b+i) ∧
      s (4*b+i)≤(fullRow k R (4*b+i)).length)
    (crop : ∀ i, i<304*k →
      s (i+1)+(rightFrameAt i).targetLeft.length=s i)
    (bad : 18<accumulatedFlux k R 0 s (76*k) d %
      fourPower (76*k)) : False := by
  have bounded := (returning_whole_clock_carry_congruence
    k R hk h s d hd margin crop).2.2
  omega

#print axioms returning_whole_clock_carry_congruence
#print axioms returning_whole_clock_carry_residue_obstruction
end NeutralNineCap.EightBulkClockCarryCongruence
