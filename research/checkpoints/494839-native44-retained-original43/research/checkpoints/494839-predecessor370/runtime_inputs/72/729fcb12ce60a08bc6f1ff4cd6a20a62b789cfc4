import P196.W20ScalarT240.Terminal57FiveHighActual
import P196.W20ScalarT240.Terminal56FifteenProfileActual

namespace W20ScalarT240.Terminal57FiveGlobal
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false

structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  incoming : ∃ z : Fin 10, ∃ x w : Fin 19, ∃ c d : Fin 2,
    Terminal56FifteenProfile.FiveProfile rows base z x w c d
  forward : ∃ w : Fin 19, ∃ a b c d : Fin 2,
    Terminal57FiveHigh.ActualProfile rows base w a b c d

theorem caps_phase57_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    ActualProfile rows base := by
  have incoming := Terminal56FifteenProfile.caps_phase57_five_correlated_profile
    width rows hc base hb hfive
  obtain ⟨_q55,_h55three,_h55four,_q56,_h56,h57,q57,_second61⟩ :=
    Terminal56FifteenProfile.caps_phase57_five_source_values width rows hc base hb hfive
  have forward := Terminal57FiveHigh.caps_phase57_five_high_profile
    width rows hc base hb q57 h57
  exact ⟨incoming,forward⟩

theorem caps_phase57_five_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5) :
    (rows.getD (base+57) []).getD 3 0∈[10,11,13,15,17,18] ∧
    (rows.getD (base+60) []).getD 3 0∈[8,9,17,18] ∧
    ((rows.getD (base+61) []).getD 2 0=11 ∨
      (rows.getD (base+61) []).getD 2 0=12) := by
  obtain ⟨_q55,_h55three,_h55four,_q56,_h56,h57,q57,_second61⟩ :=
    Terminal56FifteenProfile.caps_phase57_five_source_values width rows hc base hb hfive
  exact Terminal57FiveHigh.caps_phase57_five_high_values width rows hc base hb q57 h57

#print axioms caps_phase57_five_profile
#print axioms caps_phase57_five_values
end W20ScalarT240.Terminal57FiveGlobal
