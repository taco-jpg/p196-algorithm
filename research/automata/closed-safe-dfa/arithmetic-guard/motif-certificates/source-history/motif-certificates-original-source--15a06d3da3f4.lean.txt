import P196.OriginalMotifCapLossSeparation

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open DecimalWidthGrowth
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (hm : a.motif ≠ []),
    a.left ≠ [] :=
  P196.OriginalMotifCapLossSeparation.motif_edge_left_nonempty

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (hm : a.motif ≠ []) (k : Nat),
    columns (a.word k) 0 = a.left.getD 0 0 :=
  P196.OriginalMotifCapLossSeparation.motif_edge_head_from_left

example : ∃ (a b : Frame) (e : MotifEdge a b),
      a = (⟨[2,10], [6,12], [], some 0⟩ : Frame) ∧
      b = (⟨[5,0], [14,4], [], some 2⟩ : Frame) ∧
      e.overflow = 0 ∧ e.added = 0 ∧
      ∀ k : Nat,
        let q := columns (a.word k)
        let L := width (a.word k)
        Admissible L q ∧
        stepWord (a.word k) = b.word k ∧
        carry q L = 0 ∧ q 0 = 2 ∧ nextColumns q L 0 = 5 ∧
        nextWidth q L = L ∧ 12 ∈ a.motif ∧
        lowerPotential (nextColumns q L 0) + 1 + 4*L =
          lowerPotential (q 0) + 4*nextWidth q L :=
  P196.OriginalMotifCapLossSeparation.high_motif_tight_original_edge

#print axioms P196.OriginalMotifCapLossSeparation.motif_edge_left_nonempty
#print axioms P196.OriginalMotifCapLossSeparation.motif_edge_head_from_left
#print axioms P196.OriginalMotifCapLossSeparation.high_motif_tight_original_edge
