import P196.W20ScalarT240.Terminal13HighThirteenEarlyActual
import P196.W20ScalarT240.Terminal13HighThirteenLateActual
import P196.W20ScalarT240.Terminal11LowWidthExtension

namespace W20ScalarT240.Terminal13LowFifthEight
open ColumnNormalization Terminal13HighThirteenTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_low11_phase13_thirteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hthirteen : (rows.getD (base+13) []).getD 4 0=13) : False := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  exact caps_phase17_10781218_excluded width rows hc base hb (by omega)
    (caps_low11_thirteen_phase17_prefix width rows hc base hb k11 hentry hthirteen)

theorem caps_low11_high13_twelve
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    (rows.getD (base+13) []).take 5=[8,6,6,8,12] ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=1 := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  rcases Terminal11LowSixth.caps_phase13_one_fifth_refined
      width rows hc base hb hw k11 hentry h13one with twelve | thirteen
  · exact twelve
  · have v : ((rows.getD (base+13) []).take 5).getD 4 0=13 :=
      congrArg (fun q : List Nat => q.getD 4 0) thirteen.1
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take,
      show 4<5 from by decide,↓reduceIte] at v
    exact False.elim (caps_low11_phase13_thirteen_excluded
      width rows hc base hb k11 hentry v)

def EightCover (k v a : Nat) : Prop :=
  (k=0 ∧ Terminal13LowSixZero.LowFifthCover v a) ∨
  (k=1 ∧ v=12 ∧ a=1)

theorem caps_low11_phase13_eight_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val]) :
    EightCover
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4)
      ((rows.getD (base+13) []).getD 4 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5) := by
  have cover := Terminal11LowWidthExtension.caps_low11_phase13_nine_cover
    width rows hc base hb k11 hentry
  rcases cover with low | ⟨high,twelve | thirteen⟩
  · exact Or.inl low
  · exact Or.inr ⟨high,twelve⟩
  · exact False.elim (caps_low11_phase13_thirteen_excluded
      width rows hc base hb k11 hentry thirteen.1)

#print axioms caps_low11_phase13_thirteen_excluded
#print axioms caps_low11_high13_twelve
#print axioms caps_low11_phase13_eight_cover
end W20ScalarT240.Terminal13LowFifthEight
