import P196.W20ScalarT240.Terminal57FiveFifteenFourteenClosedActual
import P196.W20ScalarT240.Terminal57FiveFifteenNineConditionalClosedActual

namespace W20ScalarT240.Terminal57FiveFifteenClosed
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The original conditional caller has no added width, carry, or future-row premise. -/
theorem caps_phase57_five_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hfifteen : (rows.getD (base+57) []).getD 3 0=15) :
    False := by
  obtain ⟨w,x,a,b,c,d,p,selected⟩ :=
    Terminal57FiveFifteenFourteenHighClosed.caps_phase57_five_fifteen_without_high_fourteen_profile
      width rows hc base hb hfive hfifteen
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at selected
  rcases selected with nine | fourteen
  · exact Terminal57FiveFifteenNineConditionalClosed.caps_phase57_five_fifteen_nine_excluded
      width rows hc base hb hfive hfifteen (p.xval.symm.trans nine.1)
  · exact Terminal57FiveFifteenFourteenClosed.caps_phase57_five_fifteen_fourteen_excluded
      width rows hc base hb hfive hfifteen (p.xval.symm.trans fourteen.1)

#print axioms caps_phase57_five_fifteen_excluded
end W20ScalarT240.Terminal57FiveFifteenClosed
