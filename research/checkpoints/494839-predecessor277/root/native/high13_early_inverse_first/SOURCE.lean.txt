import P196.W20ScalarT240.Terminal17ElevenHighFifthActual
import P196.W20ScalarT240.Terminal13TwelveConditionalActual

namespace W20ScalarT240.Terminal13HighEarlyInverse
open ColumnNormalization Terminal13TwelveSixth Terminal13TwelveConditional
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_low11_high13_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ∃ x y : Fin 19, ∃ a b c d e f : Fin 2,
      ActualProfile rows base x.val y.val a.val b.val c.val d.val e.val f.val ∧
      EarlyInverse x.val a.val b.val c.val := by
  exact caps_low11_high13_conditional_early_profile width rows hc base hb k11 hentry h13one
    (Terminal17ElevenHighFifth.caps_low11_high13_fifth_cover width rows hc base hb k11 hentry h13one)

theorem caps_low11_high13_early_inverse
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    EarlyInverse
      ((rows.getD (base+13) []).getD 5 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6)
      (highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6)
      (highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6) := by
  exact caps_low11_high13_conditional_inverse width rows hc base hb k11 hentry h13one
    (Terminal17ElevenHighFifth.caps_low11_high13_fifth_cover width rows hc base hb k11 hentry h13one)

theorem caps_low11_high13_eighteen_seventh_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hx : (rows.getD (base+13) []).getD 5 0=18) :
    (rows.getD (base+13) []).getD 6 0≤9 := by
  obtain ⟨x,y,a,b,c,d,e,f,p,r⟩ :=
    caps_low11_high13_early_profile width rows hc base hb k11 hentry h13one
  have xv : x.val=18 := p.xval.trans hx
  have azero : a.val=0 := r.2.1 xv
  have link := p.seventh_link
  rw [azero] at link
  rw [←p.yval]
  omega

#print axioms caps_low11_high13_early_profile
#print axioms caps_low11_high13_early_inverse
#print axioms caps_low11_high13_eighteen_seventh_upper
end W20ScalarT240.Terminal13HighEarlyInverse
