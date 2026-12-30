import P196.Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteen
namespace Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteenAudit
open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example
    (J : Nat) (x w v u r3 r2 r1 d : Nat → Nat)
    (room : 6≤J)
    (ax : Admissible J x) (aw : Admissible J w)
    (av : Admissible (J+1) v) (au : Admissible (J+2) u)
    (a3 : Admissible (J+2) r3) (a2 : Admissible (J+2) r2)
    (a1 : Admissible (J+2) r1)
    (zx : carry x J=0) (gw : carry w J=1)
    (gv : carry v (J+1)=1) (zu : carry u (J+2)=0)
    (z3 : carry r3 (J+2)=0) (z2 : carry r2 (J+2)=0)
    (z1 : carry r1 (J+2)=0)
    (mx : ∀ i,i<J → nextColumns x J i=w i)
    (mw : ∀ i,i<J+1 → nextColumns w J i=v i)
    (mv : ∀ i,i<J+2 → nextColumns v (J+1) i=u i)
    (mu : ∀ i,i<J+2 → nextColumns u (J+2) i=r3 i)
    (m3 : ∀ i,i<J+2 → nextColumns r3 (J+2) i=r2 i)
    (m2 : ∀ i,i<J+2 → nextColumns r2 (J+2) i=r1 i)
    (m1 : ∀ i,i<J+2 → nextColumns r1 (J+2) i=d i)
    (hx : wordPrefix x 6=[4,9,15,5,11,13])
    (hw : wordPrefix w 5=[9,9,10,12,3])
    (hv : wordPrefix v 5=[10,9,0,4,6])
    (hu : wordPrefix u 5=[1,0,10,4,10])
    (h3 : wordPrefix r3 4=[2,1,0,10])
    (h2 : wordPrefix r2 4=[4,2,1,0])
    (h1 : wordPrefix r1 4=[8,4,2,0]) : d 4=10 ∨ d 4=11 :=
  _root_.Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteen.seven_physical_steps_force_ten_or_eleven
    J x w v u r3 r2 r1 d room ax aw av au a3 a2 a1 zx gw gv zu z3 z2 z1 mx mw mv mu m3 m2 m1 hx hw hv hu h3 h2 h1

example
    (J : Nat) (x w v u r3 r2 r1 d : Nat → Nat)
    (room : 6≤J)
    (ax : Admissible J x) (aw : Admissible J w)
    (av : Admissible (J+1) v) (au : Admissible (J+2) u)
    (a3 : Admissible (J+2) r3) (a2 : Admissible (J+2) r2)
    (a1 : Admissible (J+2) r1)
    (zx : carry x J=0) (gw : carry w J=1)
    (gv : carry v (J+1)=1) (zu : carry u (J+2)=0)
    (z3 : carry r3 (J+2)=0) (z2 : carry r2 (J+2)=0)
    (z1 : carry r1 (J+2)=0)
    (mx : ∀ i,i<J → nextColumns x J i=w i)
    (mw : ∀ i,i<J+1 → nextColumns w J i=v i)
    (mv : ∀ i,i<J+2 → nextColumns v (J+1) i=u i)
    (mu : ∀ i,i<J+2 → nextColumns u (J+2) i=r3 i)
    (m3 : ∀ i,i<J+2 → nextColumns r3 (J+2) i=r2 i)
    (m2 : ∀ i,i<J+2 → nextColumns r2 (J+2) i=r1 i)
    (m1 : ∀ i,i<J+2 → nextColumns r1 (J+2) i=d i)
    (hx : wordPrefix x 6=[4,9,15,5,11,13])
    (hw : wordPrefix w 5=[9,9,10,12,3])
    (hv : wordPrefix v 5=[10,9,0,4,6])
    (hu : wordPrefix u 5=[1,0,10,4,10])
    (h3 : wordPrefix r3 4=[2,1,0,10])
    (h2 : wordPrefix r2 4=[4,2,1,0])
    (h1 : wordPrefix r1 4=[8,4,2,0])
    (selected : (4≤d 4 ∧ d 4≤9) ∨ (13≤d 4 ∧ d 4≤18)) : False :=
  _root_.Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteen.selected_caller_sixth_thirteen_impossible
    J x w v u r3 r2 r1 d room ax aw av au a3 a2 a1 zx gw gv zu z3 z2 z1 mx mw mv mu m3 m2 m1 hx hw hv hu h3 h2 h1 selected

#print axioms _root_.Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteen.seven_physical_steps_force_ten_or_eleven
#print axioms _root_.Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteen.selected_caller_sixth_thirteen_impossible
end Direct196Overflow.BSixteenEightFourZeroSelectedCallerThirteenAudit
