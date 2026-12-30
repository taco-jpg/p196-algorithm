import P196.W20ScalarT240.Terminal56SixSixteenSixteenThreeFutureActual
import P196.W20ScalarT240.Terminal60SixNineClosedActual

namespace W20ScalarT240.Terminal56SixSixteenSixteenThreeCorrectedClosed
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (F G H K : Fin 2) (x : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal56SixSixteenSixteenThreeFuture.ActualProfile width rows base F G H K
  xval : x.val=6+H.val
  continuation : Terminal61FourteenSixSeven.ActualProfile width rows base x a b c d
  Hzero : H.val=0
  cut60_six : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0

theorem caps_phase56_six_sixteen_sixteen_three_corrected_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hThree : (rows.getD (base+55) []).getD 6 0=3) :
    ∃ F G H K : Fin 2, ∃ x : Fin 19, ∃ a b c d : Fin 2,
      ActualProfile width rows base F G H K x a b c d := by
  obtain ⟨F,G,H,K,prior⟩ :=
    Terminal56SixSixteenSixteenThreeFuture.caps_phase56_six_sixteen_sixteen_three_future_profile
      width rows hc base hb h56 h16 hSixteen hThree
  let x : Fin 19 := ⟨6+H.val,by have bound := H.isLt; omega⟩
  have xval : x.val=6+H.val := rfl
  have hx : x.val=6 ∨ x.val=7 := by
    have bound := H.isLt
    omega
  have entry61 : (rows.getD (base+61) []).take 5=[7,6,8,14,x.val] :=
    prior.q61
  obtain ⟨a,b,c,d,p⟩ :=
    Terminal61FourteenSixSeven.caps_phase61_fourteen_six_seven_profile
      width rows hc base hb x hx entry61
  have Hzero : H.val=0 := by
    have six := p.xsix
    omega
  exact ⟨F,G,H,K,x,a,b,c,d,{
    prior := prior
    xval := xval
    continuation := p
    Hzero := Hzero
    cut60_six := prior.Hcut.symm.trans Hzero }⟩

/-- The complete original-three history is retained before applying
the shared SAME60 source obstruction. Width7 is derived internally. -/
theorem caps_phase56_six_sixteen_sixteen_three_corrected_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (hSixteen : (rows.getD (base+56) []).getD 5 0=16)
    (hThree : (rows.getD (base+55) []).getD 6 0=3) : False := by
  obtain ⟨F,G,H,K,x,a,b,c,d,p⟩ :=
    caps_phase56_six_sixteen_sixteen_three_corrected_profile
      width rows hc base hb h56 h16 hSixteen hThree
  have hw7 : 7≤width :=
    Nat.le_trans (by decide : 7≤8) p.prior.width_eight
  exact Terminal60SixNineClosed.caps_phase60_six_nine_zero_excluded
    width rows hc base hb hw7 p.prior.q60 p.cut60_six

#print axioms caps_phase56_six_sixteen_sixteen_three_corrected_profile
#print axioms caps_phase56_six_sixteen_sixteen_three_corrected_excluded
end W20ScalarT240.Terminal56SixSixteenSixteenThreeCorrectedClosed
