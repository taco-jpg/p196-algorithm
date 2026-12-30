import Lean
import P196.W20ScalarT240.Terminal61SixFourSevenClosedAlgebra
import P196.W20ScalarT240.Terminal61SixFourFourthActual
import P196.W20ScalarT240.Terminal65ThirteenFourFourthActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal61SixFourSevenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196SixFourSevenClosedEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_edge)
private abbrev actual_edge := p196SixFourSevenClosedEdge
elab "p196SixFourSevenClosedPhase" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.phase_lt)
private abbrev phase_lt := p196SixFourSevenClosedPhase
elab "p196SixFourSevenClosedForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_forward)
private abbrev actual_forward := p196SixFourSevenClosedForward
elab "p196SixFourSevenClosedValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_value)
private abbrev take_value := p196SixFourSevenClosedValue
elab "p196SixFourSevenClosedTakeSucc" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.take_succ_getD)
private abbrev take_succ_getD := p196SixFourSevenClosedTakeSucc
elab "p196SixFourSevenClosedCut" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal61SixFourFourthActual
    `W20ScalarT240.Terminal61SixFourFourth.actual_cut)
private abbrev actual_cut := p196SixFourSevenClosedCut

structure MiddleProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (h d : Fin 2) : Prop where
  later65 : ∃ x : Fin 19, ∃ A B C : Fin 2,
    Terminal65ThirteenFourFourth.ActualProfile rows base x A B C
  width_five : 5≤width
  wval : w.val=(Q rows base 64).getD 4 0
  hcut : h.val=H rows base 64 4
  dcut : d.val=H rows base 64 5
  source_link : h.val=(w.val+d.val)/10
  q64 : (Q rows base 64).take 5=[15,9,3,10,w.val]
  q65three : (Q rows base 65).take 3=[5,13,4]
  image65 : (Q rows base 65).take 4=image65 w.val d.val
  q65 : (Q rows base 65).take 4=[5,13,4,0]
  cut65_four : H rows base 65 4=0
  w_nine : w.val=9
  d_zero : d.val=0

theorem caps_phase64_ten_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 64).take 4=[15,9,3,10]) :
    ∃ w : Fin 19, ∃ h d : Fin 2, MiddleProfile width rows base w h d := by
  have hw5 := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw5
  have ports64 := edge_ports width (base+64) _ _
    (actual_edge width rows hc _ (phase_lt base 64 hb (by decide)))
  have index4 : 4<(Q rows base 64).length := by
    rw [ports64.1]
    omega
  let w0 := (Q rows base 64).getD 4 0
  have q64wide : (Q rows base 64).take 5=[15,9,3,10,w0] := by
    rw [take_succ_getD _ 4 index4,entry]
    rfl
  have wb : w0≤18 := ports64.2.2.1 w0
    (List.mem_of_mem_take (by rw [q64wide]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q64 : (Q rows base 64).take 5=[15,9,3,10,w.val] := q64wide
  obtain ⟨h,hcut,out64four⟩ := actual_forward width rows hc base hb
    64 (by decide) 4 (by decide) hw4 3 (by decide)
  change (Q rows base 65).take 3=
    (step 64 ((Q rows base 64).take 4) h.val).take 3 at out64four
  rw [entry] at out64four
  have entry65 : (Q rows base 65).take 3=[5,13,4] :=
    out64four.trans (prefix65 h)
  obtain ⟨x,A,B,C,later⟩ :=
    Terminal65ThirteenFourFourth.caps_phase65_thirteen_four_fourth_profile
      width rows hc base hb entry65
  obtain ⟨d,dcut,out64five⟩ := actual_forward width rows hc base hb
    64 (by decide) 5 (by decide) hw5 4 (by decide)
  have image : (Q rows base 65).take 4=image65 w.val d.val := by
    change (Q rows base 65).take 4=
      (step 64 ((Q rows base 64).take 5) d.val).take 4 at out64five
    simpa only [q64,image65] using out64five
  have zero65 : (Q rows base 65).getD 3 0=0 :=
    later.wval.symm.trans later.fourth_zero
  have imageZero : (image65 w.val d.val).getD 3 0=0 :=
    (take_value _ _ 4 3 (by decide) image).symm.trans zero65
  have selected := zero_preimage w.val d.val
    (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ d.isLt) imageZero
  have source := actual_cut width rows hc (base+64)
    (phase_lt base 64 hb (by decide)) 4 hw5 _ q64 d dcut
  have sourceLink : h.val=(w.val+d.val)/10 := hcut.trans source
  have fixed65 : (Q rows base 65).take 4=[5,13,4,0] := by
    simpa only [later.fourth_zero] using later.q65
  exact ⟨w,h,d,{
    later65 := ⟨x,A,B,C,later⟩
    width_five := hw5
    wval := rfl
    hcut := hcut
    dcut := dcut
    source_link := sourceLink
    q64 := q64
    q65three := entry65
    image65 := image
    q65 := fixed65
    cut65_four := later.acut.symm.trans later.first_zero
    w_nine := selected.1
    d_zero := selected.2 }⟩

theorem middle_profile_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Fin 19) (h d : Fin 2)
    (p : MiddleProfile width rows base w h d) : False := by
  have q64 : (Q rows base 64).take 5=[15,9,3,10,9] := by
    simpa only [p.w_nine] using p.q64
  have cut64 : H rows base 64 5=0 := p.dcut.symm.trans p.d_zero
  have before : base+64-1=base+63 := by omega
  have next63 : (base+63+1)%240=base+64 := by omega
  have next64 : (base+64+1)%240=base+65 := by omega
  have edge63 := actual_edge width rows hc (base+63)
    (phase_lt base 63 hb (by decide))
  have edge64 := actual_edge width rows hc (base+64)
    (phase_lt base 64 hb (by decide))
  rw [next63] at edge63
  rw [next64] at edge64
  have ports64 := edge_ports width (base+64) _ _ edge64
  have lowBound : leftLow (base+64) (cut (base+64))≤1 := by
    simpa only [lowCarryAt_zero] using ports64.2.2.2.1 0
  have low64 : lowCarryAt (Q rows base 64)
      (leftLow (base+64) (cut (base+64))) 5=1 := by
    change (norm ((Q rows base 64).take 5)
      (leftLow (base+64) (cut (base+64)))).2=1
    rw [q64]
    exact low_five _ lowBound
  have index4 : 4<(Q rows base 64).length := by
    rw [ports64.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) p.width_five
  have value4 : (Q rows base 64).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) q64
  have previous : highDigitAt (Q rows base 64) (scalarCarry (base+64)) (5-1)=9 := by
    change highDigitAt (Q rows base 64) (scalarCarry (base+64)) 4=9
    rw [highDigitAt_eq _ _ 4 index4,value4]
    change (9+H rows base 64 5)%10=9
    rw [cut64]
  have edgeA : edgeB width (base+64-1) (Q rows base 63) (Q rows base 64)=true := by
    simpa only [before] using edge63
  have clockA : clock (base+64-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+64-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+64)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+64)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have target : highCarryAt (Q rows base 65)
      (scalarCarry ((base+64+1)%240)) (5-1)=0 := by
    simpa only [next64] using p.cut65_four
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+64)
    (Q rows base 63) (Q rows base 64) (Q rows base 65)
    edgeA edge64 clockA advanceA clockB advanceB 5 (by decide)
    p.width_five low64 cut64 target previous

theorem caps_phase64_ten_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 64).take 4=[15,9,3,10]) : False := by
  obtain ⟨w,h,d,p⟩ := caps_phase64_ten_profile width rows hc base hb entry
  exact middle_profile_excluded width rows hc base hb w h d p

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior61 : ∃ r : Fin 19, ∃ A B C D : Fin 2,
    Terminal61SixFourFourth.ActualProfile rows base r A B C D
  middle64 : ∃ w : Fin 19, ∃ h d : Fin 2, MiddleProfile width rows base w h d
  q61 : (Q rows base 61).take 4=[7,6,4,7]
  q64 : (Q rows base 64).take 4=[15,9,3,10]
  q65 : (Q rows base 65).take 3=[5,13,4]

theorem caps_phase61_six_four_seven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 61).take 4=[7,6,4,7]) :
    ActualProfile width rows base := by
  have entry3 : (Q rows base 61).take 3=[7,6,4] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry
  obtain ⟨r,A,B,C,D,prior⟩ :=
    Terminal61SixFourFourth.caps_phase61_six_four_fourth_profile
      width rows hc base hb entry3
  have r7 : r.val=7 := prior.rval.trans (take_value _ _ 4 3 (by decide) entry)
  have selected := profile_seven_rows _ _ _ _ _ _ _ _ prior.scalar r7
  have q64 : (Q rows base 64).take 4=[15,9,3,10] := prior.q64.trans selected.1
  have q65 : (Q rows base 65).take 3=[5,13,4] := prior.q65.trans selected.2
  exact {
    prior61 := ⟨r,A,B,C,D,prior⟩
    middle64 := caps_phase64_ten_profile width rows hc base hb q64
    q61 := entry
    q64 := q64
    q65 := q65 }

theorem caps_phase61_six_four_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 61).take 4=[7,6,4,7]) : False := by
  have prior := caps_phase61_six_four_seven_profile width rows hc base hb entry
  obtain ⟨w,h,d,p⟩ := prior.middle64
  exact middle_profile_excluded width rows hc base hb w h d p

#print axioms caps_phase64_ten_profile
#print axioms middle_profile_excluded
#print axioms caps_phase64_ten_excluded
#print axioms caps_phase61_six_four_seven_profile
#print axioms caps_phase61_six_four_seven_excluded
end W20ScalarT240.Terminal61SixFourSevenClosed
