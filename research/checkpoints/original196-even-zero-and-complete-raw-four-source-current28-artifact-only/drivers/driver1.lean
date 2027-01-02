import P196.OriginalCountObserver.EvenZeroStockInverse
namespace P196.OriginalCountObserver.EvenZeroStockInverseAudit
open Agent107.FoldedTransducer
open FoldedDecimal (BadWord)
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.EvenZeroStockInverse
open P196.OriginalCountObserver.FirstHit89QuietGapFamily

def api_even_zero_inverse_grammar :
    ∀ (cap : List Nat), 0 < cap.length → ∀ (k : Nat) (p : Word),
      (Ready p ∧ stepWord p = ⟨cap ++ List.replicate (k+2) 0,none⟩) ↔
        EvenZeroInverseGrammar cap k p :=
  @P196.OriginalCountObserver.EvenZeroStockInverse.even_zero_inverse_grammar

def api_even_zero_parent_normal_form :
    ∀ (cap : List Nat), 0 < cap.length → ∀ (k : Nat) (p : Word),
      Ready p → stepWord p = ⟨cap ++ List.replicate (k+2) 0,none⟩ →
      ∃ front : List Nat, front.length = cap.length ∧
        (p = ⟨front ++ List.replicate (k+2) 0,none⟩ ∨
         p = ⟨front ++ List.replicate (k+2) 9,none⟩ ∨
         p = ⟨front ++ List.replicate (k+1) 0,some 0⟩) :=
  @P196.OriginalCountObserver.EvenZeroStockInverse.even_zero_parent_normal_form

def api_none_nine_parent_step :
    ∀ k : Nat, Ready (noneNineParent k) ∧
      stepWord (noneNineParent k) = middleParent k :=
  @P196.OriginalCountObserver.EvenZeroStockInverse.none_nine_parent_step

def api_nonzero_carry_safe_two_step_predecessor :
    ∀ k : Nat, Ready (noneNineParent (k+1)) ∧
      ¬ BadWord (width (noneNineParent (k+1))) (columns (noneNineParent (k+1))) ∧
      stepWord (noneNineParent (k+1)) = middleParent (k+1) ∧
      stepWord (middleParent (k+1)) = family (k+1) :=
  @P196.OriginalCountObserver.EvenZeroStockInverse.nonzero_carry_safe_two_step_predecessor

#print axioms api_even_zero_inverse_grammar
#print axioms api_even_zero_parent_normal_form
#print axioms api_none_nine_parent_step
#print axioms api_nonzero_carry_safe_two_step_predecessor
end P196.OriginalCountObserver.EvenZeroStockInverseAudit
