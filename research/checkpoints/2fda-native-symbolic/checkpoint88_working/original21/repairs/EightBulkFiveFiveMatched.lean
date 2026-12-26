import P196.NeutralNineCap.EightBulkNineFiveFive
import P196.NeutralNineCap.EightBulkClosingFiveCorridor
import P196.PaperMod11.Words

/-! The actual carry restriction excludes the longer physical suffix
[14,9,5,5,1,4]. Whole matched bulk copies supply14,9 even when the
number of free copies is zero. The small copies decomposition below is
the existing SeventeenMatchedTail.collar_copies_last_two proof pattern;
no charge or carry theorem is rederived. -/
namespace NeutralNineCap.EightBulkFiveFiveMatched
open PaperMod11
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem returning_full_not_fourteen_nine_five_five_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[14,9,5,5,1,4]) : False := by
  have hs : word 0++R 0=(P++[14])++[9,5,5,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hc := EightBulkNineFiveFive.returning_full_nine_five_five_prefix_zero
    k R hk h (P++[14]) hs
  rw [N152CarrySeparation.NeutralRunInverse.exit_append] at hc
  simp only [exitCarry] at hc
  omega

theorem no_returning_copies_five_five_tail
    (k n : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hroot : R 0=copies (word 0) n++[5,5,1,4]) : False := by
  have hlast (m : Nat) : ∃ P, word 0++copies (word 0) m=P++[14,9] := by
    induction m with
    | zero => exact ⟨[0,16,5,8,3,11],rfl⟩
    | succ m ih =>
        obtain ⟨P,hP⟩ := ih
        refine ⟨word 0++P,?_⟩
        simp only [copies_succ,hP,List.append_assoc]
  obtain ⟨P,hP⟩ := hlast n
  apply returning_full_not_fourteen_nine_five_five_tail k R hk h P
  calc
    word 0++R 0=(word 0++copies (word 0) n)++[5,5,1,4] := by
      simp only [hroot,List.append_assoc]
    _=(P++[14,9])++[5,5,1,4] := by rw [hP]
    _=P++[14,9,5,5,1,4] := by
      simp only [List.append_assoc,List.cons_append,List.nil_append]

/-- The fourth coefficient is initially unrestricted. The actual closing
and opening intersection forces5 before the matched-prefix obstruction
is applied to the same returned family. -/
theorem no_returning_copies_five_tail
    (k n : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (x : Nat) (hroot : R 0=copies (word 0) n++[x,5,1,4]) : False := by
  have hs : word 0++R 0=(word 0++copies (word 0) n)++[x,5,1,4] := by
    simp only [hroot,List.append_assoc]
  have hx := EightBulkClosingFiveCorridor.returning_full_five_fourth_eq_five
    k R hk h (word 0++copies (word 0) n) x hs
  apply no_returning_copies_five_five_tail k n R hk h
  simpa only [hx] using hroot

#print axioms returning_full_not_fourteen_nine_five_five_tail
#print axioms no_returning_copies_five_five_tail
#print axioms no_returning_copies_five_tail
end NeutralNineCap.EightBulkFiveFiveMatched
