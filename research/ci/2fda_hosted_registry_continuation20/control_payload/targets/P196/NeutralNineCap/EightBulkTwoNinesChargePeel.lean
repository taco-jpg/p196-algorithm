import P196.NeutralNineCap.EightBulkSuffixPeelCharge
import P196.NeutralNineCap.EightBulkTwoNinesPredecessors
import P196.NeutralNineCap.EightBulkTwoNinesOneTenPredecessors

/-! SOURCE ONLY. Reuse the generic same-return suffix charge together with
the actual two-nine predecessor restrictions. These are obstructions to
specified cap-only deletions, not exclusions of the original cap family.
The same positive304*k clock and every original physical edge are retained.
-/
namespace NeutralNineCap.EightBulkTwoNinesChargePeel

open Agent2Exterior PaperMod11
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkSuffixPeelCharge

set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000

/-- Every actual predecessor allowed by the two-nine opening/closing
intersection obstructs deletion of the nine-cell suffix. Charge alone
would permit5 or16; the original family's actual predecessor bounds
exclude both, without constructing any auxiliary returned family. -/
theorem no_nine_tail_returning_suffix_deletion
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (hR : EightBulkMass.ReturningRightCaps (304*k) R)
    (S T : Nat → List Nat) (b : Nat)
    (hdelete : ∀ t, t<304*k → R t=S t++T t)
    (hzero : T 0=[b,0,7,9,9,5,5,1,4]) :
    ¬EightBulkMass.ReturningRightCaps (304*k) S := by
  intro hS
  have hroot : R 0=S 0++[b,0,7,9,9,5,5,1,4] := by
    simpa only [hzero] using hdelete 0 (by omega)
  have hfull :
      word 0++R 0=(word 0++S 0)++[b,0,7,9,9,5,5,1,4] := by
    simp only [hroot,List.append_assoc]
  have hb :=
    EightBulkTwoNinesPredecessors.returning_full_two_nines_predecessor_options
      k R hk hR (word 0++S 0) b hfull
  have hc := returning_root_append_charge_odd
    k R S [b,0,7,9,9,5,5,1,4] hk hR hS hroot (by simp only [List.length_cons, List.length_nil]; decide)
  have hsum : alternatingSum [b,0,7,9,9,5,5,1,4]=(b:Int)+10 := by
    simp only [alternatingSum] <;> omega
  rw [hsum] at hc
  omega

/-- In the predecessor1/10 branches, retaining one more removed coefficient
also fails: the actual predecessor is8 or17, and none of those correlated
ten-cell suffixes has the even charge0 required by a second return. -/
theorem no_one_ten_ten_tail_returning_suffix_deletion
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (hR : EightBulkMass.ReturningRightCaps (304*k) R)
    (S T : Nat → List Nat) (x b : Nat) (hb : b=1 ∨ b=10)
    (hdelete : ∀ t, t<304*k → R t=S t++T t)
    (hzero : T 0=[x,b,0,7,9,9,5,5,1,4]) :
    ¬EightBulkMass.ReturningRightCaps (304*k) S := by
  intro hS
  have hroot : R 0=S 0++[x,b,0,7,9,9,5,5,1,4] := by
    simpa only [hzero] using hdelete 0 (by omega)
  have hfull :
      word 0++R 0=(word 0++S 0)++[x,b,0,7,9,9,5,5,1,4] := by
    simp only [hroot,List.append_assoc]
  have hx := (EightBulkTwoNinesOneTenPredecessors.returning_full_one_ten_predecessors
    k R hk hR (word 0++S 0) x b hb hfull).1
  have hc := returning_root_append_charge_even
    k R S [x,b,0,7,9,9,5,5,1,4] hk hR hS hroot (by simp only [List.length_cons, List.length_nil]; decide)
  have hsum : alternatingSum [x,b,0,7,9,9,5,5,1,4]=(x:Int)-(b:Int)-10 := by
    simp only [alternatingSum] <;> omega
  rw [hsum] at hc
  omega

#print axioms no_nine_tail_returning_suffix_deletion
#print axioms no_one_ten_ten_tail_returning_suffix_deletion
end NeutralNineCap.EightBulkTwoNinesChargePeel
