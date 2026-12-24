import P196.NeutralNineCap.EightBulkMatchedSixTail
import P196.NeutralNineCap.SparsePrefixCharge

/-! The existing matched-six-tail obstruction also survives an arbitrary
neutral-nine spacer after the matched full bulk copies. The all-nine
alternating-charge formula is imported directly, so no second induction
or finite tail certificate is introduced. The physical five-tail gate
and the eleven-edge seven-tail obstruction are reused unchanged.
-/
namespace NeutralNineCap.EightBulkMatchedNeutralRun

open Agent2Exterior PaperMod11
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- A neutral-nine spacer cannot repair the matched-copy tail family.
Both copy counts are arbitrary, the final two coefficients are initially
unrestricted, and the hypothesis remains a full positive304*k return. -/
theorem no_returning_copies_nines_zero_one_one_four (k n m : Nat)
    (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (b c : Nat)
    (hroot : R 0=copies (word 0) n++(List.replicate m 9++[b,c,0,1,1,4])) :
    False := by
  cases m with
  | zero =>
      apply EightBulkMatchedSixTail.no_returning_copies_zero_one_one_four k n R hk h b c
      simpa only [List.replicate_zero,List.nil_append] using hroot
  | succ m =>
      have hc9 := (EightBulkMatchedSixTail.returning_full_five_tail_gate k R hk h
        (word 0++copies (word 0) n++List.replicate (m+1) 9++[b]) c (by
          simp only [hroot,List.append_assoc,List.cons_append,List.nil_append])).1
      subst c
      have h0 := h 0 (by omega)
      have hb : b≤18 := by
        apply h0.1 b
        apply List.mem_append_right
        rw [hroot]
        simp
      have hp : paritySign (copies (word 0) n).length=1 :=
        sign_copies_even (word 0) (by decide) n
      have hrp : paritySign (R 0).length=paritySign (m+1) := by
        rw [hroot,List.length_append,List.length_append,List.length_replicate,
          paritySign_add,paritySign_add,hp]
        change (1:Int)*(paritySign (m+1)*1)=paritySign (m+1)
        simp only [Int.one_mul,Int.mul_one]
      have hA : alternatingSum (word 0)= -22 := by decide
      have hcopies : alternatingSum (copies (word 0) n)=(n:Int)*(-22) := by
        simpa only [hA] using alternating_copies_even (word 0) (by decide) n
      have hc := EightBulkRootCharge.returning_right_cap_root_charge k R hk h
      rw [hrp] at hc
      rw [hroot,alternatingSum_append,alternatingSum_append,hcopies,hp,
        neutral_prefix_charge,List.length_replicate] at hc
      simp only [alternatingSum,Int.one_mul,Int.sub_zero] at hc
      have hb10 : b=10 := by
        by_cases hm : (m+1)%2=0
        · simp only [paritySign_mod,hm,ite_true] at hc
          omega
        · simp only [paritySign_mod,hm,ite_false] at hc
          omega
      apply EightBulkSevenTail.no_returning_full_seven_tail k R hk h
        (word 0++copies (word 0) n++List.replicate m 9)
      rw [hroot,List.replicate_succ',hb10]
      simp only [EightBulkSevenTail.rootSuffix,List.append_assoc,
        List.cons_append,List.nil_append]

#print axioms no_returning_copies_nines_zero_one_one_four
end NeutralNineCap.EightBulkMatchedNeutralRun
