import P196.W20ScalarT240.Terminal73SixteenResidualActual
import P196.W20ScalarT240.Terminal73TwelveFourthPortsActual
import P196.W20ScalarT240.Terminal0SixFourthReturn

namespace W20ScalarT240.Terminal73SixteenReturn
open ColumnNormalization Terminal76Boundary Terminal73SixteenResidual
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev take_succ_getD := p196SeventyThreeFourteenTakeSucc
private abbrev actual_edge := p196LateLowerEdge

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (b c d e f g a5 b5 c5 : Fin 2) : Prop where
  prior : Terminal73SixteenResidual.ActualProfile width rows base x b c d e f g a5 b5 c5
  d_one : d.val=1
  cut76_one : highCarryAt (Q rows base 76) (scalarCarry (base+76)) 4=1
  cut79_one : highCarryAt (Q rows base 79) (scalarCarry (base+79)) 3=1
  qnext : (rows.getD ((base+80)%240) []).take 3=[17,3,6]
  next_fourth : (rows.getD ((base+80)%240) []).getD 3 0=0 ∨
    (rows.getD ((base+80)%240) []).getD 3 0=1 ∨
    (rows.getD ((base+80)%240) []).getD 3 0=2 ∨
    (rows.getD ((base+80)%240) []).getD 3 0=10 ∨
    (rows.getD ((base+80)%240) []).getD 3 0=11

theorem residual_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (b c d e f g a5 b5 c5 : Fin 2)
    (p : Terminal73SixteenResidual.ActualProfile width rows base x b c d e f g a5 b5 c5) :
    ActualProfile width rows base x b c d e f g a5 b5 c5 := by
  have db := d.isLt
  have cases : d.val=0 ∨ d.val=1 := by omega
  have d1 : d.val=1 := by
    rcases cases with d0 | d1
    · exact False.elim
        (Terminal73TwelveFourthPorts.caps_phase75_twelve_low_dead
          width rows hc base hb p.q75 p.q76 p.cut75
          (p.prior.dcut.symm.trans d0) p.cut77)
    · exact d1
  have qnext : (rows.getD ((base+80)%240) []).take 3=[17,3,6] := by
    simpa only [d1] using p.qnext
  have portsNext := edge_ports width ((base+80)%240) _ _
    (actual_edge width rows hc ((base+80)%240) (Nat.mod_lt _ (by decide)))
  let y := (rows.getD ((base+80)%240) []).getD 3 0
  have next4 : (rows.getD ((base+80)%240) []).take 4=[17,3,6,y] := by
    calc
      _ = (rows.getD ((base+80)%240) []).take 3 ++ [y] :=
        take_succ_getD _ 3 (by rw [portsNext.1]; have hw := p.width5; omega)
      _ = [17,3,6,y] := by rw [qnext]; rfl
  have yb : y≤18 := portsNext.2.2.1 y
    (List.mem_of_mem_take (by rw [next4]; simp))
  have cover := Terminal0SixFourthReturn.caps_next_base_1736_fourth_cover_refined
    width rows hc base hb (Nat.le_trans (by decide : 4≤5) p.width5) y yb next4
  exact {
    prior := p
    d_one := d1
    cut76_one := p.prior.dcut.symm.trans d1
    cut79_one := p.cut79.trans d1
    qnext := qnext
    next_fourth := cover }

theorem caps_phase73_sixteen_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,16]) :
    ∃ x : Fin 19, ∃ b c d e f g a5 b5 c5 : Fin 2,
      ActualProfile width rows base x b c d e f g a5 b5 c5 := by
  obtain ⟨x,b,c,d,e,f,g,a5,b5,c5,p⟩ :=
    caps_phase73_sixteen_residual_profile width rows hc base hb entry
  exact ⟨x,b,c,d,e,f,g,a5,b5,c5,
    residual_return_profile width rows hc base hb x b c d e f g a5 b5 c5 p⟩

theorem caps_phase73_sixteen_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,16]) :
    ((Q rows base 73).getD 4 0=9 ∨ (Q rows base 73).getD 4 0=14) ∧
    (rows.getD ((base+80)%240) []).take 3=[17,3,6] ∧
    (rows.getD ((base+80)%240) []).getD 3 0∈[0,1,2,10,11] := by
  obtain ⟨x,b,c,d,e,f,g,a5,b5,c5,p⟩ :=
    caps_phase73_sixteen_return_profile width rows hc base hb entry
  have fifth := fifth_values x a5 b5 c5 p.prior.fifth_selected
  have actualFifth : (Q rows base 73).getD 4 0=9 ∨ (Q rows base 73).getD 4 0=14 := by
    simpa only [p.prior.xval] using fifth
  have fourth : (rows.getD ((base+80)%240) []).getD 3 0∈[0,1,2,10,11] := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using p.next_fourth
  exact ⟨actualFifth,p.qnext,fourth⟩

#print axioms residual_return_profile
#print axioms caps_phase73_sixteen_return_profile
#print axioms caps_phase73_sixteen_return
end W20ScalarT240.Terminal73SixteenReturn
