import Lean
import P196.W20ScalarT240.Terminal61FourteenEightHighSixthsActual
import P196.W20ScalarT240.Terminal65ThirteenEightTenEightSmallClosedActual

namespace W20ScalarT240.Terminal61FourteenEightSixthEight
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SixthEightEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_edge)
private abbrev actual_edge := p196SixthEightEdge
elab "p196SixthEightTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_succ_getD)
private abbrev take_succ_getD := p196SixthEightTakeSucc

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w x : Fin 19) (a b c d k : Fin 2) (u : Fin 19) (D : Fin 2) : Prop where
  prior : Terminal61FourteenEightSixtyFive.ActualProfile
    width rows base w x a b c d k u D
  source_eight : (rows.getD (base+61) []).getD 5 0=8
  cut63_six_zero : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 6=0
  u_eleven : u.val=11
  q65 : (rows.getD (base+65) []).take 5=[5,13,8,10,7]
  upper65 : (rows.getD (base+65) []).getD 5 0≤11

theorem profile_sixth_eight_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w x : Fin 19) (a b c d k : Fin 2) (u : Fin 19) (D : Fin 2)
    (prior : Terminal61FourteenEightSixtyFive.ActualProfile
      width rows base w x a b c d k u D)
    (eight : (rows.getD (base+61) []).getD 5 0=8) :
    ActualProfile width rows base w x a b c d k u D := by
  obtain ⟨C,Ccut,uvalue,fifth,upper⟩ :=
    Terminal61FourteenEightHighSixths.profile_sixth_eight_bounds
      width rows hc base hb w x a b c d k u D prior eight
  have hw7 := prior.prior.width_seven
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  let z := (rows.getD (base+65) []).getD 5 0
  have q65five : (rows.getD (base+65) []).take 5=[5,13,8,10,7+C.val] := by
    calc
      _=(rows.getD (base+65) []).take 4 ++ [(rows.getD (base+65) []).getD 4 0] :=
        take_succ_getD _ 4 (by rw [ports65.1]; omega)
      _=[5,13,8,10,7+C.val] := by rw [prior.q65four,fifth]
  have q65six : (rows.getD (base+65) []).take 6=[5,13,8,10,7+C.val,z] := by
    calc
      _=(rows.getD (base+65) []).take 5 ++ [z] :=
        take_succ_getD _ 5 (by rw [ports65.1]; omega)
      _=[5,13,8,10,7+C.val,z] := congrArg (fun q : List Nat => q ++ [z]) q65five
  have czero : C.val=0 := by
    by_cases zero : C.val=0
    · exact zero
    · have cb := C.isLt
      have cone : C.val=1 := by omega
      have entry8 : (rows.getD (base+65) []).take 6=[5,13,8,10,8,z] := by
        simpa only [cone] using q65six
      have zbound : z≤13 := by
        change (rows.getD (base+65) []).getD 5 0≤13
        omega
      exact False.elim
        (Terminal65ThirteenEightTenEightSmallClosed.caps_phase65_thirteen_eight_ten_eight_small_excluded
          width rows hc base hb z zbound entry8)
  exact {
    prior := prior,
    source_eight := eight,
    cut63_six_zero := Ccut.symm.trans czero,
    u_eleven := by omega,
    q65 := by simpa only [czero,Nat.add_zero] using q65five,
    upper65 := by omega }

#print axioms profile_sixth_eight_refined
end W20ScalarT240.Terminal61FourteenEightSixthEight
