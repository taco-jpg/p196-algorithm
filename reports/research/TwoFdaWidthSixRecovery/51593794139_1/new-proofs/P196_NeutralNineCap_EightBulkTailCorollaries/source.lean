import P196.NeutralNineCap.EightBulkSevenTail
import P196.PaperMod11.Words

/-! Recover the earlier eight-tail and matched-copy statements from the
stronger seven-tail obstruction. This route does not import or restart
the unobserved EightBulkEightTailArithmetic gate. It contains only list
reassociation and the existing whole-word-copy identity.
-/
namespace NeutralNineCap.EightBulkTailCorollaries

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 1000000

theorem no_returning_full_eight_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[14,9,10,9,0,1,1,4]) : False := by
  apply EightBulkSevenTail.no_returning_full_seven_tail k R hk h (P++[14])
  simpa only [EightBulkSevenTail.rootSuffix,List.append_assoc,
    List.cons_append,List.nil_append] using hroot

theorem no_returning_cap_eight_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[14,9,10,9,0,1,1,4]) : False := by
  apply no_returning_full_eight_tail k R hk h (word 0++P)
  rw [hroot,List.append_assoc]

/-- The retained full bulk collar supplies the required preceding9 even
when n=0, so the free six-cell suffix need not itself contain seven cells. -/
theorem no_returning_copies_six_tail (k n : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hroot : R 0=PaperMod11.copies (word 0) n++[10,9,0,1,1,4]) : False := by
  have hcomm : word 0++PaperMod11.copies (word 0) n=
      PaperMod11.copies (word 0) n++word 0 := LatticeBand.rp_succ' (word 0) n
  have hword : word 0=[0,16,5,8,3,11,14,9] := by rfl
  apply EightBulkSevenTail.no_returning_full_seven_tail k R hk h
    (PaperMod11.copies (word 0) n++[0,16,5,8,3,11,14])
  rw [hroot,←List.append_assoc,hcomm,hword]
  simp only [EightBulkSevenTail.rootSuffix,List.append_assoc,
    List.cons_append,List.nil_append]

#print axioms no_returning_full_eight_tail
#print axioms no_returning_cap_eight_tail
#print axioms no_returning_copies_six_tail
end NeutralNineCap.EightBulkTailCorollaries
