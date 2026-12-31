import P196.W20ScalarT240.Terminal76EighteenLowTailClosedAlgebra
import P196.W20ScalarT240.Terminal73FourteenFourthFutureActual
import P196.W20ScalarT240.Terminal65ThirteenEightFourteenSixNineBoundaryActual
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenBoundaryActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal76EighteenLowTailClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut
private abbrev take_value := p196SeventyThreeFourteenTakeValue
private abbrev take_succ_getD := p196SeventyThreeFourteenTakeSucc

theorem caps_phase76_eighteen_low_tail_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q76 : (rows.getD (base+76) []).take 4=[1,2,13,18])
    (q77 : (rows.getD (base+77) []).take 3=[3,6,13])
    (cut77 : highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 3=0)
    (cut79 : highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 3=0) :
    False := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw5
  have ports76 := edge_ports width (base+76) _ _
    (actual_edge width rows hc (base+76) (by omega))
  let w : Nat := (rows.getD (base+76) []).getD 4 0
  have q76five : (rows.getD (base+76) []).take 5=[1,2,13,18,w] := by
    calc
      _ = (rows.getD (base+76) []).take 4 ++ [w] :=
        take_succ_getD _ 4 (by rw [ports76.1]; omega)
      _ = [1,2,13,18,w] := by rw [q76]; rfl
  have wb : w≤18 :=
    ports76.2.2.1 _ (List.mem_of_mem_take (by rw [q76five]; simp))
  obtain ⟨d76,d76cut,out76⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 76 (by decide) (by decide) 5 (by decide) hw5 4 (by decide)
  have q77raw : (rows.getD (base+77) []).take 4=
      (step 76 [1,2,13,18,w] d76.val).take 4 := by
    simpa only [q76five] using out76
  have value77 := take_value _ ((step 76 [1,2,13,18,w] d76.val).take 4)
    4 3 (by decide) q77raw
  have equation77 : (rows.getD (base+77) []).getD 3 0=
      (w+1)%10+(18+(w+d76.val)/10)%10 :=
    value77.trans (coordinate76 w d76.val)
  let x : Nat := (rows.getD (base+77) []).getD 3 0
  have lower : 8≤x := by
    change 8≤(rows.getD (base+77) []).getD 3 0
    rw [equation77]
    exact fourth77_lower w d76.val wb (Nat.le_of_lt_succ d76.isLt)
  have ports77 := edge_ports width (base+77) _ _
    (actual_edge width rows hc (base+77) (by omega))
  have q77four : (rows.getD (base+77) []).take 4=[3,6,13,x] := by
    calc
      _ = (rows.getD (base+77) []).take 3 ++ [x] :=
        take_succ_getD _ 3 (by rw [ports77.1]; omega)
      _ = [3,6,13,x] := by rw [q77]; rfl
  obtain ⟨a77,a77cut,out77⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 77 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q78raw : (rows.getD (base+78) []).take 4=
      (step 77 [3,6,13,x] a77.val).take 4 := by
    simpa only [q77four] using out77
  have rec77 := actual_cut width rows hc (base+77) (by omega) 3 hw4
    [3,6,13,x] q77four a77 a77cut
  change highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 3=
    (x+a77.val)/10 at rec77
  rw [cut77] at rec77
  have gate77 : (x+a77.val)/10=0 := rec77.symm
  let u : Nat := (x+1)%10+(x+a77.val)%10
  have q78 : (rows.getD (base+78) []).take 4=[7,13,6,u] :=
    q78raw.trans (row78_literal x a77.val gate77)
  obtain ⟨b78,b78cut,out78⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 78 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  have q79raw : (rows.getD (base+79) []).take 4=
      (step 78 [7,13,6,u] b78.val).take 4 := by
    simpa only [q78] using out78
  have ports79 := edge_ports width (base+79) _ _
    (actual_edge width rows hc (base+79) (by omega))
  let c79 : Fin 2 :=
    ⟨highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 4,
      Nat.lt_succ_of_le (ports79.2.2.2.2.1 4)⟩
  have c79cut : c79.val=
      highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 4 := rfl
  have rec79 := actual_cut width rows hc (base+79) (by omega) 3 hw4
    ((step 78 [7,13,6,u] b78.val).take 4) q79raw c79 c79cut
  rw [cut79,coordinate78] at rec79
  let v : Nat := u%10+(6+(u+b78.val)/10)%10
  have gate79 : (v+c79.val)/10=0 := rec79.symm
  exact low_pair_excluded x a77.val u b78.val v c79.val
    (Nat.le_of_lt_succ a77.isLt) (Nat.le_of_lt_succ b78.isLt)
    (Nat.le_of_lt_succ c79.isLt) lower gate77 rfl rfl gate79

private theorem late_profile_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (a b c d e f g : Fin 2)
    (p : Terminal73FourteenFourthFuture.ActualProfile width rows base a b c d e f g) :
    False := by
  exact caps_phase76_eighteen_low_tail_excluded width rows hc base hb p.q76 p.q77
    (p.ecut.symm.trans p.selected.2.2.1)
    (p.gcut.symm.trans p.selected.2.2.2)

theorem caps_phase73_fourteen_fourth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+73) []).take 3=[11,12,14])
    (lower : 5≤(rows.getD (base+73) []).getD 3 0)
    (upper : (rows.getD (base+73) []).getD 3 0≤14) : False := by
  obtain ⟨a,b,c,d,e,f,g,p⟩ :=
    Terminal73FourteenFourthFuture.caps_phase73_fourteen_fourth_profile
      width rows hc base hb entry lower upper
  exact late_profile_excluded width rows hc base hb a b c d e f g p

theorem caps_phase65_thirteen_eight_fourteen_six_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+65) []).take 6=[5,13,8,14,16,9]) : False := by
  have p :=
    Terminal65ThirteenEightFourteenSixNineBoundary.caps_phase65_thirteen_eight_fourteen_six_nine_boundary_profile
      width rows hc base hb entry
  obtain ⟨a,b,c,d,e,f,g,late⟩ := p.boundary
  exact late_profile_excluded width rows hc base hb a b c d e f g late

theorem caps_phase56_six_sixteen_twelve_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16) : False := by
  have p :=
    Terminal56SixSixteenTwelveSixteenThirteenBoundary.caps_phase56_six_sixteen_twelve_sixteen_thirteen_boundary_profile
      width rows hc base hb h56 h16 h12 h61
  obtain ⟨a,b,c,d,e,f,g,late⟩ := p.boundary.boundary
  exact late_profile_excluded width rows hc base hb a b c d e f g late

#print axioms caps_phase76_eighteen_low_tail_excluded
#print axioms caps_phase73_fourteen_fourth_excluded
#print axioms caps_phase65_thirteen_eight_fourteen_six_nine_excluded
#print axioms caps_phase56_six_sixteen_twelve_sixteen_excluded
end W20ScalarT240.Terminal76EighteenLowTailClosed
