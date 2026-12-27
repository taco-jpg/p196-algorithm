import P196.Actual196BSecondNongrowingRootOneInteriorInverse

/-!
A uniform growing witness connects the saved512-word bit family to its fixed
eleven-column parent. The same carry bit is retained at both ports of each
interior step. No finite family enumeration is used.

The paired statement also retains the existing exact nongrowing predecessor
of the same family word. Neither local membership asserts actual reachability
or arbitrary-depth ancestry. Strict compilation remains pending.
-/
namespace Actual196BSecondNongrowingRootOneFamilyConnection

open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneInteriorInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def fixedParent : List Nat := [10,4,6,3,6,6,10,16,9,9,9]

/-- At interior coefficients, the two adjacent carry bits cancel in the sum. -/
theorem bit_pair_step (A B p q : Nat)
    (hA : 1 ≤ A) (hA8 : A ≤ 8) (hB : 1 ≤ B) (hB8 : B ≤ 8)
    (hp : p ≤ 1) (hq : q ≤ 1) :
    B+9*q < 19 ∧ q < 2 ∧ carry (A+9*p) q = p ∧
      A+B = lowDigit (B+9*q) p + lowDigit (A+9*p) q ∧
      carry (B+9*q) p = q := by
  have hp' : p = 0 ∨ p = 1 := by omega
  have hq' : q = 0 ∨ q = 1 := by omega
  rcases hp' with rfl | rfl <;>
    rcases hq' with rfl | rfl <;>
    unfold carry lowDigit <;>
    refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

/-- Preserve the exact tail and both equal incoming carry ports. -/
theorem prepend_bit_pair (A B p q : Nat) (v s : List Nat)
    (hA : 1 ≤ A) (hA8 : A ≤ 8) (hB : 1 ≤ B) (hB8 : B ≤ 8)
    (hp : p ≤ 1) (hq : q ≤ 1)
    (tail : OverflowTail v s (B+9*q) q q) :
    OverflowTail ((A+B) :: v) ((B+9*q) :: s) (A+9*p) p p := by
  obtain ⟨ha,hz,hhigh,hout,hlow⟩ :=
    bit_pair_step A B p q hA hA8 hB hB8 hp hq
  refine OverflowTail.cons ha hz hhigh hout ?_
  rw [hlow]
  exact tail

/-- All nine independent bits give a witness in the growing mode. -/
theorem family_longCompatible_fixed_parent
    (b2 b3 b4 b5 b6 b7 b8 b9 b10 : Nat)
    (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1)
    (h8 : b8 ≤ 1) (h9 : b9 ≤ 1) (h10 : b10 ≤ 1) :
    LongCompatible fixedParent (familyWord b2 b3 b4 b5 b6 b7 b8 b9 b10) := by
  have tail10 : OverflowTail [] [] (1+9*b10) b10 b10 := by
    apply OverflowTail.nil
    refine ⟨0,by decide,?_⟩
    unfold carry
    omega
  have tail9 := prepend_bit_pair 8 1 b9 b10 [] []
    (by decide) (by decide) (by decide) (by decide) h9 h10 tail10
  have tail8 := prepend_bit_pair 1 8 b8 b9 [9] [1+9*b10]
    (by decide) (by decide) (by decide) (by decide) h8 h9 tail9
  have tail7 := prepend_bit_pair 8 1 b7 b8 [9,9] [8+9*b9,1+9*b10]
    (by decide) (by decide) (by decide) (by decide) h7 h8 tail8
  have tail6 := prepend_bit_pair 8 8 b6 b7 [9,9,9]
    [1+9*b8,8+9*b9,1+9*b10]
    (by decide) (by decide) (by decide) (by decide) h6 h7 tail7
  have tail5 := prepend_bit_pair 2 8 b5 b6 [16,9,9,9]
    [8+9*b7,1+9*b8,8+9*b9,1+9*b10]
    (by decide) (by decide) (by decide) (by decide) h5 h6 tail6
  have tail4 := prepend_bit_pair 4 2 b4 b5 [10,16,9,9,9]
    [8+9*b6,8+9*b7,1+9*b8,8+9*b9,1+9*b10]
    (by decide) (by decide) (by decide) (by decide) h4 h5 tail5
  have tail3 := prepend_bit_pair 2 4 b3 b4 [6,10,16,9,9,9]
    [2+9*b5,8+9*b6,8+9*b7,1+9*b8,8+9*b9,1+9*b10]
    (by decide) (by decide) (by decide) (by decide) h3 h4 tail4
  have tail2 := prepend_bit_pair 1 2 b2 b3 [6,6,10,16,9,9,9]
    [4+9*b4,2+9*b5,8+9*b6,8+9*b7,1+9*b8,8+9*b9,1+9*b10]
    (by decide) (by decide) (by decide) (by decide) h2 h3 tail3
  have tail1 := prepend_bit_pair 5 1 1 b2 [3,6,6,10,16,9,9,9]
    [2+9*b3,4+9*b4,2+9*b5,8+9*b6,8+9*b7,1+9*b8,8+9*b9,1+9*b10]
    (by decide) (by decide) (by decide) (by decide) (by decide) h2 tail2
  apply LongCompatible.overflow (a := 9) (by decide) (by decide) (by rfl)
  change OverflowTail [4,6,3,6,6,10,16,9,9,9]
    [14,1+9*b2,2+9*b3,4+9*b4,2+9*b5,8+9*b6,
      8+9*b7,1+9*b8,8+9*b9,1+9*b10] 9 0 1
  refine OverflowTail.cons (a := 14) (z := 1)
    (by decide) (by decide) (by rfl) (by rfl) ?_
  exact tail1

/-- Two consecutive local inverse memberships retain the same middle word. -/
theorem family_parent_and_next
    (b2 b3 b4 b5 b6 b7 b8 b9 b10 : Nat)
    (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1)
    (h8 : b8 ≤ 1) (h9 : b9 ≤ 1) (h10 : b10 ≤ 1) :
    familyWord b2 b3 b4 b5 b6 b7 b8 b9 b10 ∈ pred2 fixedParent ∧
      interiorPredecessor (familyWord b2 b3 b4 b5 b6 b7 b8 b9 b10) 0 0 ∈
        pred2 (familyWord b2 b3 b4 b5 b6 b7 b8 b9 b10) := by
  exact ⟨longCompatible_mem_pred2
    (family_longCompatible_fixed_parent b2 b3 b4 b5 b6 b7 b8 b9 b10
      h2 h3 h4 h5 h6 h7 h8 h9 h10),
    family_nongrowing_mem b2 b3 b4 b5 b6 b7 b8 b9 b10
      h2 h3 h4 h5 h6 h7 h8 h9 h10⟩

#print axioms family_parent_and_next

end Actual196BSecondNongrowingRootOneFamilyConnection
