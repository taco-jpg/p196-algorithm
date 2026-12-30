import P196.W20ScalarT240.Terminal77FourFifthFourSixthActual
import P196.W20ScalarT240.Terminal0SixElevenFourteen

/-! Shared exclusion of the actual Q77 prefix32484 with sixth9 or10. -/
namespace W20ScalarT240.Terminal77FourFifthFourExclusion
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem caps_phase77_32484_high_sixth_false
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (a : Nat) (ha : a≤1)
    (hentry : (rows.getD (base+77) []).take 6=[3,2,4,8,4,9+a])
    (h77 : highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1) : False := by
  have profile := Terminal77FourFifthFourSixth.caps_phase77_32484_high_sixth_profile
    width rows hc base hb hw a ha hentry h77
  let b := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 6
  let e := highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 6
  have edge77 := caps_late_partial_edge width rows hc base hb
    77 (by decide) (by decide) 6 (by decide) hw
  have edge79 := LatePrefixBoundary.caps_phase79_partial_edge width rows hc base hb
    6 (by decide) hw
  have bb : b≤1 := (partial_edge_forward 77 _ _ b edge77).1
  have eb : e≤1 := (partial_edge_forward 79 _ _ e edge79).1
  have lowOrNine : (rows.getD ((base+80)%240) []).getD 5 0≤3 ∨
      (rows.getD ((base+80)%240) []).getD 5 0=9 := by
    rcases profile.1 with low | high
    · exact Or.inr low.2.2.2.2.2.2
    · have equation : (rows.getD ((base+80)%240) []).getD 5 0=2*b+e :=
        high.2.2.2
      exact Or.inl (by omega)
  exact Terminal0SixElevenFourteen.caps_next_base_17361114_low_sixth_excluded
    width rows hc base hb hw ((rows.getD ((base+80)%240) []).getD 5 0) lowOrNine profile.2

#print axioms caps_phase77_32484_high_sixth_false
end W20ScalarT240.Terminal77FourFifthFourExclusion
