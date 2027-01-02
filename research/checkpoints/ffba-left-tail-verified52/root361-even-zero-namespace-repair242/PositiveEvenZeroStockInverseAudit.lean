import P196.OriginalCountObserver.PositiveEvenZeroStockInverse
namespace P196.OriginalCountObserver.PositiveEvenZeroStockInverseAudit
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.PositiveEvenZeroStockInverse

def api_positive_even_zero_inverse_grammar :
    ∀ (cap : List Nat), 0 < cap.length → ∀ (k : Nat) (p : Word),
      (Ready p ∧ stepWord p = ⟨cap ++ List.replicate (k+1) 0,none⟩) ↔
        PositiveEvenZeroGrammar cap k p :=
  @P196.OriginalCountObserver.PositiveEvenZeroStockInverse.positive_even_zero_inverse_grammar

def api_positive_even_zero_parent_normal_form :
    ∀ (cap : List Nat), 0 < cap.length → ∀ (k : Nat) (p : Word),
      Ready p → stepWord p = ⟨cap ++ List.replicate (k+1) 0,none⟩ →
      ∃ front : List Nat, front.length = cap.length ∧
        (p = ⟨front ++ List.replicate (k+1) 0,none⟩ ∨
         p = ⟨front ++ List.replicate (k+1) 9,none⟩ ∨
         p = ⟨front ++ List.replicate k 0,some 0⟩ ∨
         (k = 0 ∧ p = ⟨front,some 10⟩)) :=
  @P196.OriginalCountObserver.PositiveEvenZeroStockInverse.positive_even_zero_parent_normal_form

def api_single_zero_center_ten_witness :
    Ready (⟨[9],some 10⟩ : Word) ∧
      stepWord ⟨[9],some 10⟩ = ⟨[10,0],none⟩ :=
  @P196.OriginalCountObserver.PositiveEvenZeroStockInverse.single_zero_center_ten_witness

#print axioms api_positive_even_zero_inverse_grammar
#print axioms api_positive_even_zero_parent_normal_form
#print axioms api_single_zero_center_ten_witness
end P196.OriginalCountObserver.PositiveEvenZeroStockInverseAudit
