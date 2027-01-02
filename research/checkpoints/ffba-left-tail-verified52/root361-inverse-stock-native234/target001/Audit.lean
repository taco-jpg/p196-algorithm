import P196.OriginalCountObserver.QuietGapInverseStock

namespace P196.OriginalCountObserver.QuietGapInverseStockAudit

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.FirstHit89QuietGapFamily
open P196.OriginalCountObserver.QuietGapInverseStock

set_option autoImplicit false
set_option Elab.async false

theorem original_zero_suffix_cases
    (b n : Nat) (hb : b ≤ 1)
    (front cap xs : List Nat) (s t : State) (c : Option Nat)
    (hfront : PairPath (initial b) front cap s) (hn : front ≠ [])
    (htail : PairPath s xs (List.replicate (n+1) 0) t)
    (ht : Terminal t c) (hc : terminalCenter t c = some 0) :
    (b = 0 ∧ xs = List.replicate (n+1) 0 ∧ c = some 0) ∨
    (b = 1 ∧ xs = List.replicate (n+1) 0 ∧ c = none) ∨
    (b = 1 ∧ xs = List.replicate (n+1) 9 ∧ c = none) :=
  P196.OriginalCountObserver.QuietGapInverseStock.original_zero_suffix_cases b n hb front cap xs s t c hfront hn htail ht hc

theorem family_inverse_grammar (k : Nat) (p : Word) :
    (Ready p ∧ stepWord p = family (k+1)) ↔ InverseGrammar (k+1) p :=
  P196.OriginalCountObserver.QuietGapInverseStock.family_inverse_grammar k p

theorem family_parent_normal_form (k : Nat) (p : Word)
    (hr : Ready p) (he : stepWord p = family (k+1)) :
    ∃ front : List Nat, front.length = 13 ∧
      (p = ⟨front ++ List.replicate (k+1) 0, some 0⟩ ∨
       p = ⟨front ++ List.replicate (k+1) 0, none⟩ ∨
       p = ⟨front ++ List.replicate (k+1) 9, none⟩) :=
  P196.OriginalCountObserver.QuietGapInverseStock.family_parent_normal_form k p hr he

theorem nine_parent_original (k : Nat) :
    P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.ModElevenReady
      (nineParent k) ∧
    ¬ BadWord (width (nineParent k)) (columns (nineParent k)) ∧
    stepWord (nineParent k) = family k :=
  P196.OriginalCountObserver.QuietGapInverseStock.nine_parent_original k

theorem inverse_grammar_definition (k : Nat) (p : Word) : InverseGrammar k p ↔
    ∃ front : List Nat, front.length = 13 ∧
      ((PairPath (initial 0) front [8,8,1,3,2,0,0,0,2,3,1,8,8]
          (⟨0,0,0,-1,true⟩ : State) ∧
          p = ⟨front ++ List.replicate k 0,some 0⟩) ∨
       (PairPath (initial 1) front [8,8,1,3,2,0,0,0,2,3,1,8,8]
          (⟨1,0,0,0,true⟩ : State) ∧
          p = ⟨front ++ List.replicate k 0,none⟩) ∨
       (PairPath (initial 1) front [8,8,1,3,2,0,0,0,2,3,1,8,8]
          (⟨1,1,1,0,true⟩ : State) ∧
          p = ⟨front ++ List.replicate k 9,none⟩)) := Iff.rfl

theorem nine_parent_definition (k : Nat) : nineParent k =
    (⟨[17,0,1,2,0,0,0,0,2,1,0,17,9] ++ List.replicate k 9,none⟩ : Word) := rfl

#print axioms P196.OriginalCountObserver.QuietGapInverseStockAudit.original_zero_suffix_cases
#print axioms P196.OriginalCountObserver.QuietGapInverseStockAudit.family_inverse_grammar
#print axioms P196.OriginalCountObserver.QuietGapInverseStockAudit.family_parent_normal_form
#print axioms P196.OriginalCountObserver.QuietGapInverseStockAudit.nine_parent_original

end P196.OriginalCountObserver.QuietGapInverseStockAudit
