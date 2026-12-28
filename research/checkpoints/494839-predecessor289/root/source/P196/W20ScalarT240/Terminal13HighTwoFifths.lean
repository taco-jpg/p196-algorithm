import P196.W20ScalarT240.Terminal13HighEarlyFourInverse
import P196.W20ScalarT240.Terminal17FourteenExcluded
import P196.W20ScalarT240.Terminal17ElevenClosedActual

namespace W20ScalarT240.Terminal13HighTwoFifths
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Both complete earlier witnesses are retained on the identical actual rows. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat) : Prop where
  early : ∃ x y : Fin 19, ∃ a b c d e f : Fin 2,
    Terminal13TwelveSixth.ActualProfile rows base
      x.val y.val a.val b.val c.val d.val e.val f.val ∧
    Terminal13HighEarlyFourInverse.FourInverse x.val a.val b.val c.val
  late : Terminal17ElevenHighFifth.ActualProfile rows base
  fifth : (rows.getD (base+17) []).getD 4 0=10 ∨
    (rows.getD (base+17) []).getD 4 0=15

theorem caps_low11_high13_two_fifths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    (rows.getD (base+17) []).getD 4 0=10 ∨
    (rows.getD (base+17) []).getD 4 0=15 := by
  have cover := Terminal17SixteenSixthFuture.caps_low11_high13_four_fifths
    width rows hc base hb k11 hentry h13one
  rcases cover with ten | eleven | fourteen | fifteen
  · exact Or.inl ten
  · exact (Terminal17ElevenClosed.caps_low11_high13_eleven_excluded
      width rows hc base hb k11 hentry h13one eleven).elim
  · exact (Terminal17FourteenExcluded.caps_low11_high13_fourteen_excluded
      width rows hc base hb k11 hentry h13one fourteen).elim
  · exact Or.inr fifteen

theorem caps_low11_high13_two_fifths_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ActualProfile rows base := by
  exact {
    early := Terminal13HighEarlyFourInverse.caps_low11_high13_four_inverse_profile
      width rows hc base hb k11 hentry h13one
    late := Terminal17ElevenHighFifth.caps_low11_high13_fifth_profile
      width rows hc base hb k11 hentry h13one
    fifth := caps_low11_high13_two_fifths
      width rows hc base hb k11 hentry h13one
  }

#print axioms caps_low11_high13_two_fifths
#print axioms caps_low11_high13_two_fifths_profile
end W20ScalarT240.Terminal13HighTwoFifths

