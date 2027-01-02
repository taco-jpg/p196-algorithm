import P196.OriginalMotifScalarRightPeelObstruction
open P196.OriginalMotifCertificate
set_option autoImplicit false
set_option Elab.async false

example : ∃ (a b : Frame) (e : MotifEdge a b),
      a = (⟨[10,5,15,6], [6], [6,15,1], some 4⟩ : Frame) ∧
      b = (⟨[1,6,11,12], [12], [12,7,5], none⟩ : Frame) ∧
      0 < (a.right.takeWhile (fun q => decide (q = 6))).length ∧
      0 < (b.right.takeWhile (fun q => decide (q = 12))).length ∧
      ∀ z : Frame,
        MotifEdge (⟨a.left, a.motif, a.right.tail, a.center⟩ : Frame) z →
        False :=
  P196.OriginalMotifScalarRightPeelObstruction.positive_right_stock_does_not_allow_peeling

example : ∃ (a b : Frame) (e : MotifEdge a b),
      a = (⟨[13,10,3,12], [12], [12,3,17], some 6⟩ : Frame) ∧
      b = (⟨[4,5,4,6], [6], [6,11,14], none⟩ : Frame) ∧
      0 < (a.right.takeWhile (fun q => decide (q = 12))).length ∧
      0 < (b.right.takeWhile (fun q => decide (q = 6))).length ∧
      ∀ z : Frame,
        MotifEdge (⟨a.left, a.motif, a.right.tail, a.center⟩ : Frame) z →
        False :=
  P196.OriginalMotifScalarRightPeelObstruction.negative_right_stock_does_not_allow_peeling
#print axioms P196.OriginalMotifScalarRightPeelObstruction.positive_right_stock_does_not_allow_peeling
#print axioms P196.OriginalMotifScalarRightPeelObstruction.negative_right_stock_does_not_allow_peeling
