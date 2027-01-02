import P196.OriginalCountObserver.PositiveNineStockInverse

namespace P196.OriginalCountObserver.PositiveNineStockInverseAudit
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.NineOutputPortGrammar
open P196.OriginalCountObserver.PositiveNineStockInverse
set_option autoImplicit false
set_option Elab.async false

theorem NineStockInverseGrammar_definition
    (cap : List Nat) (n : Nat) (z : Option Nat) (p : Word) :
    NineStockInverseGrammar cap n z p ↔
      ∃ (b : Nat) (front back : List Nat) (s t : State),
        b ≤ 1 ∧ front.length = cap.length ∧
        PairPath (initial b) front cap s ∧
        FinishedNineSuffix s back n t p.center z ∧
        p.pairs = front ++ back := Iff.rfl

theorem positive_nine_stock_inverse_grammar
    (cap : List Nat) (hcap : cap ≠ []) (k : Nat)
    (z : Option Nat) (p : Word) :
    (Ready p ∧ stepWord p = ⟨cap ++ List.replicate (k+1) 9,z⟩) ↔
      NineStockInverseGrammar cap (k+1) z p := by
  exact P196.OriginalCountObserver.PositiveNineStockInverse.positive_nine_stock_inverse_grammar cap hcap k z p

theorem positive_nine_stock_parent_components
    (cap : List Nat) (hcap : cap ≠ []) (k : Nat)
    (z : Option Nat) (p : Word)
    (hr : Ready p)
    (he : stepWord p = ⟨cap ++ List.replicate (k+1) 9,z⟩) :
    ∃ (b : Nat) (front back : List Nat) (i j : Port) (e : Option Nat),
      b ≤ 1 ∧ front.length = cap.length ∧ p.pairs = front ++ back ∧
      PairPath (initial b) front cap (portState i) ∧
      NineWalk i back j ∧ (p.center,e,z) ∈ finishRows j ∧
      k+1 = back.length + e.toList.length ∧
      component i = component j ∧ component i < 6 := by
  exact P196.OriginalCountObserver.PositiveNineStockInverse.positive_nine_stock_parent_components cap hcap k z p hr he

#check P196.OriginalCountObserver.PositiveNineStockInverseAudit.NineStockInverseGrammar_definition
#check P196.OriginalCountObserver.PositiveNineStockInverseAudit.positive_nine_stock_inverse_grammar
#check P196.OriginalCountObserver.PositiveNineStockInverseAudit.positive_nine_stock_parent_components
#print axioms P196.OriginalCountObserver.PositiveNineStockInverseAudit.positive_nine_stock_inverse_grammar
#print axioms P196.OriginalCountObserver.PositiveNineStockInverseAudit.positive_nine_stock_parent_components
end P196.OriginalCountObserver.PositiveNineStockInverseAudit
