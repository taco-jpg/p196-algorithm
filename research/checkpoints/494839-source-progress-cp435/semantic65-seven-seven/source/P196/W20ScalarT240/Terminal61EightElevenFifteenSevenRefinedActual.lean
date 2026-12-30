import P196.W20ScalarT240.Terminal65ThirteenSevenSevenClosedActual
import P196.W20ScalarT240.Terminal61EightElevenFifteenSevenLateActual

namespace W20ScalarT240.Terminal61EightElevenFifteenSevenRefined
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

def Output (rows : List (List Nat)) (base : Nat) : Prop :=
  (((Q rows base 65).take 4=[5,13,7,3] ∧ H rows base 65 4=1) ∨
    ((Q rows base 65).take 4=[5,13,7,8] ∧ H rows base 65 4=0)) ∧
  (((Q rows base 69).take 4=[12,14,13,8] ∧ H rows base 69 4=1) ∨
    ((Q rows base 69).take 4=[12,14,13,9] ∧ H rows base 69 4=0)) ∧
  (Q rows base 73).getD 2 0∈[11,12,13]

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal61EightElevenFifteenSevenLate.OriginalProfile width rows base
  selected : Output rows base

theorem profile_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61EightElevenFifteenSevenLate.OriginalProfile width rows base) :
    ActualProfile width rows base := by
  have selected := prior.selected
  rcases selected with bad | good
  · exact False.elim
      (Terminal65ThirteenSevenSevenClosed.caps_phase65_thirteen_seven_seven_excluded
        width rows hc base hb bad.1)
  · have not14 := Terminal73FourteenClosed.caps_phase73_third_ne_fourteen
      width rows hc base hb
    have values : (Q rows base 73).getD 2 0∈[11,12,13] := by
      have oldValues := good.2.2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at oldValues ⊢
      omega
    exact ⟨prior,good.1,good.2.1,values⟩

theorem caps_phase57_thirteen_eleven_seven_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (hseven : (Q rows base 65).getD 2 0=7) :
    ActualProfile width rows base := by
  have prior := Terminal61EightElevenFifteenSevenLate.caps_phase57_thirteen_eleven_seven_late_profile
    width rows hc base hb hfive hthirteen heleven hseven
  exact profile_refined width rows hc base hb prior

theorem caps_phase57_thirteen_eleven_seven_refined_futures
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (hseven : (Q rows base 65).getD 2 0=7) :
    Output rows base :=
  (caps_phase57_thirteen_eleven_seven_refined_profile
    width rows hc base hb hfive hthirteen heleven hseven).selected

#print axioms profile_refined
#print axioms caps_phase57_thirteen_eleven_seven_refined_profile
#print axioms caps_phase57_thirteen_eleven_seven_refined_futures
end W20ScalarT240.Terminal61EightElevenFifteenSevenRefined
