import P196.W20ScalarT240.Terminal57FiveReturnGlobalActual
import P196.W20ScalarT240.Terminal57FiveTenClosedActual
import P196.W20ScalarT240.Terminal57FiveElevenClosedActual
import P196.W20ScalarT240.Terminal57FiveFifteenLowClosedActual

namespace W20ScalarT240.Terminal57FiveResidual
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal57FiveReturnGlobal.ActualProfile rows base
  remaining : ((rows.getD (base+57) []).getD 3 0,
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)∈
      [(13,0),(15,1),(17,1)]

theorem profile_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (p : Terminal57FiveReturnGlobal.ActualProfile rows base) :
    ActualProfile rows base := by
  refine ⟨p,?_⟩
  have remaining := p.remaining
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at remaining ⊢
  rcases remaining with h10 | h11 | h13 | h15low | h15high | h17
  · exact False.elim (Terminal57FiveTenClosed.caps_phase57_five_ten_excluded
      width rows hc base hb hfive h10.1)
  · exact False.elim (Terminal57FiveElevenClosed.caps_phase57_five_eleven_excluded
      width rows hc base hb hfive h11.1)
  · exact Or.inl h13
  · have high := Terminal57FiveFifteenLowClosed.caps_phase57_five_fifteen_cut_one
      width rows hc base hb hfive h15low.1
    exact False.elim (Nat.zero_ne_one (h15low.2.symm.trans high))
  · exact Or.inr (Or.inl h15high)
  · exact Or.inr (Or.inr h17)

theorem caps_phase57_five_residual_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    ActualProfile rows base :=
  profile_refined width rows hc base hb hfive
    (Terminal57FiveReturnGlobal.caps_phase57_five_return_profile
      width rows hc base hb hfive)

theorem caps_phase57_five_residual_pairs
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    ((rows.getD (base+57) []).getD 3 0,
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)∈
        [(13,0),(15,1),(17,1)] :=
  (caps_phase57_five_residual_profile width rows hc base hb hfive).remaining

theorem caps_phase57_five_residual_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    (rows.getD (base+57) []).getD 3 0∈[13,15,17] := by
  have pairs := caps_phase57_five_residual_pairs width rows hc base hb hfive
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pairs
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases pairs with h13 | h15 | h17
  · exact Or.inl h13.1
  · exact Or.inr (Or.inl h15.1)
  · exact Or.inr (Or.inr h17.1)

#print axioms profile_refined
#print axioms caps_phase57_five_residual_profile
#print axioms caps_phase57_five_residual_pairs
#print axioms caps_phase57_five_residual_values
end W20ScalarT240.Terminal57FiveResidual
