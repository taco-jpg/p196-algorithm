import Lean
import P196.W20ScalarT240.Terminal60SixNineClosedAlgebra
import P196.W20ScalarT240.Terminal61FourteenSixSevenActual

namespace W20ScalarT240.Terminal60SixNineClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196SixtySixNineEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_edge)
elab "p196SixtySixNineForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_forward)
elab "p196SixtySixNineTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.take_succ_getD)
elab "p196SixtySixNineCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61EightHighFifthActual
    `W20ScalarT240.Terminal61EightHighFifth.actual_cut)
private abbrev actual_edge := p196SixtySixNineEdge
private abbrev actual_forward := p196SixtySixNineForward
private abbrev take_succ_getD := p196SixtySixNineTakeSucc
private abbrev actual_cut := p196SixtySixNineCut

/-- The SAME moving60 edge and the separate61/63 cut5 ports rule out
this source60 prefix with its actual cut6 zero. -/
theorem caps_phase60_six_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw7 : 7≤width)
    (entry60 : (rows.getD (base+60) []).take 6=[11,14,10,7,16,9])
    (zero60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=0) :
    False := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have ht60 : base+60<240 := by omega
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc (base+60) ht60)
  let r0 := (rows.getD (base+60) []).getD 6 0
  have raw60 : (rows.getD (base+60) []).take 7=[11,14,10,7,16,9,r0] := by
    calc
      _ = (rows.getD (base+60) []).take 6 ++ [r0] :=
        take_succ_getD _ 6 (by rw [ports60.1]; omega)
      _ = [11,14,10,7,16,9,r0] := by rw [entry60]; rfl
  have rb : r0≤18 := ports60.2.2.1 r0
    (List.mem_of_mem_take (by rw [raw60]; simp))
  let r : Fin 19 := ⟨r0,Nat.lt_succ_of_le rb⟩
  have q60 : (rows.getD (base+60) []).take 7=[11,14,10,7,16,9,r.val] := raw60
  obtain ⟨s,scut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw7 6 (by decide)
  have rec60 := actual_cut width rows hc (base+60) ht60 6 hw7 _ q60 s scut
  have first : (r.val+s.val)/10=0 := by
    simpa using rec60.symm.trans zero60
  have q61raw : (rows.getD (base+61) []).take 6=row61 r s := by
    change (rows.getD (base+61) []).take 6=
      (step 60 ((rows.getD (base+60) []).take 7) s.val).take 6 at out60
    rw [q60] at out60
    exact out60
  have entry61 : (rows.getD (base+61) []).take 5=[7,6,8,14,6] := by
    have crop : (rows.getD (base+61) []).take 5=(row61 r s).take 5 := by
      simpa only [List.take_take] using congrArg (List.take 5) q61raw
    exact crop.trans (source61 r s first)
  obtain ⟨A5,B5,C5,D5,future⟩ :=
    Terminal61FourteenSixSeven.caps_phase61_fourteen_six_seven_profile
      width rows hc base hb (6 : Fin 19) (Or.inl rfl) entry61
  have zero61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=0 :=
    future.acut.symm.trans future.azero
  have zero63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0 :=
    future.ccut.symm.trans future.czero
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 6 (by decide) hw6 6 (by decide)
  have q62raw : (rows.getD (base+62) []).take 6=row62 r s a := by
    change (rows.getD (base+62) []).take 6=
      (step 61 ((rows.getD (base+61) []).take 6) a.val).take 6 at out61
    rw [q61raw] at out61
    exact out61
  have rec61 := actual_cut width rows hc (base+61) (by omega) 5 hw6 _ q61raw a acut
  have second : ((row61 r s).getD 5 0+a.val)/10=0 :=
    rec61.symm.trans zero61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw6 6 (by decide)
  have q63raw : (rows.getD (base+63) []).take 6=row63 r s a b := by
    change (rows.getD (base+63) []).take 6=
      (step 62 ((rows.getD (base+62) []).take 6) b.val).take 6 at out62
    rw [q62raw] at out62
    exact out62
  have value63 : (row63 r s a b).getD 5 0=13 := forced63 r s a b first second
  obtain ⟨c,ccut,_⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw6 6 (by decide)
  have rec63 := actual_cut width rows hc (base+63) (by omega) 5 hw6 _ q63raw c ccut
  rw [value63,zero63] at rec63
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  omega

#print axioms caps_phase60_six_nine_zero_excluded
end W20ScalarT240.Terminal60SixNineClosed
