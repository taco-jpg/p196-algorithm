import Lean
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenHigh49IncomingAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenNextActual
import P196.W20ScalarT240.Terminal49HighTenElevenSeventhActual
import P196.W20ScalarT240.ShiftedColumnTrap

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenHigh49Incoming
open ColumnNormalization
open Terminal56SixSixteenSixteenTwoEightIncoming
open Terminal56SixSixteenTwelveSixteenFourClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196TwelveHelper0
private abbrev phase_lt := p196TwelveHelper1
private abbrev take_value := p196TwelveHelper4
private abbrev take_succ_getD := p196TwelveHelper5
private abbrev getD_bound := p196TwelveHelper7

elab "p196High49R13PhaseEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal49HighTenElevenSeventhActual
    `W20ScalarT240.Terminal49HighTenElevenSeventh.phase_edge)
elab "p196High49R13ShiftedCell" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.ShiftedColumnTrap
    `W20ScalarT240.ShiftedColumnTrap.shifted_cell)
elab "p196High49R13OrdinaryCell" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.ShiftedColumnTrap
    `W20ScalarT240.ShiftedColumnTrap.nonmoving_cell)
private abbrev phase_edge := p196High49R13PhaseEdge
private abbrev shifted_cell := p196High49R13ShiftedCell
private abbrev ordinary_cell := p196High49R13OrdinaryCell

theorem caps_shifted50_reflected
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (i : Nat) (hi0 : 0<i) (hi : i<width) :
    (Q rows base 51).getD i 0=
      reflected ((Q rows base 50).getD (i-1) 0) ((Q rows base 50).getD i 0)
        (L rows base 50 i) (H rows base 50 (i+1)) := by
  have edge := phase_edge width rows hc base hb 50 (by decide)
  have ports := edge_ports width (base+50) _ _ edge
  have idx : i<(Q rows base 50).length := by rw [ports.1]; exact hi
  have prev : i-1<(Q rows base 50).length := by omega
  have clk : clock (base+50)=1 := by rcases hb with rfl | rfl | rfl <;> decide
  have adv : advance (base+50)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have cell := shifted_cell width (base+50) (Q rows base 50) (Q rows base 51)
    edge clk adv i hi0 hi
  rw [lowDigitAt_eq _ _ i idx,highDigitAt_eq _ _ (i-1) prev] at cell
  have eqi : i-1+1=i := by omega
  rw [eqi,highCarryAt_eq _ _ i idx] at cell
  exact cell

theorem caps_ordinary51_double
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (i : Nat) (hi : i<width) :
    (Q rows base 52).getD i 0=
      doubled (L rows base 51 i) ((Q rows base 51).getD i 0)
        (H rows base 51 (i+1)) := by
  have edge := phase_edge width rows hc base hb 51 (by decide)
  have ports := edge_ports width (base+51) _ _ edge
  have idx : i<(Q rows base 51).length := by rw [ports.1]; exact hi
  have clk : clock (base+51)=0 := by rcases hb with rfl | rfl | rfl <;> decide
  have adv : advance (base+51)≠1 := by rcases hb with rfl | rfl | rfl <;> decide
  have cell := ordinary_cell width (base+51) (Q rows base 51) (Q rows base 52)
    edge clk adv i hi
  rw [lowDigitAt_eq _ _ i idx,highDigitAt_eq _ _ i idx] at cell
  exact cell

theorem caps_phase56_six_sixteen_twelve_sixteen_width_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : (Q rows base 56).getD 4 0=16)
    (h12 : (Q rows base 56).getD 5 0=12)
    (h61 : (Q rows base 61).getD 4 0=16) : 10≤width := by
  obtain ⟨j,w,a,b,c,d,e,f,g,h,k,B,C,D,p⟩ :=
    Terminal56SixSixteenTwelveSixteenThirteenNext.caps_phase56_six_sixteen_twelve_sixteen_thirteen_next_profile
      width rows hc base hb h56 h16 h12 h61
  have observed := take_value _ _ 9 8 (by decide) p.q54
  have value : (Q rows base 54).getD 8 0=
      Terminal56SixSixteenTwelveSixteenThirteenNext.out54 w.val a.val := by
    by_cases hj : j.val=0 <;>
      simpa [Terminal56SixSixteenTwelveSixteenThirteenNext.source54,hj] using observed
  have selected : (Q rows base 54).getD 8 0=1 ∨ (Q rows base 54).getD 8 0=6 := by
    rcases p.selected with first | second
    · rw [first.1,first.2.1] at value
      exact Or.inl value
    · rw [second.1,second.2.1] at value
      exact Or.inr value
  by_cases enough : 10≤width
  · exact enough
  · have nine : width=9 := by have old := p.width_nine; omega
    have tail := caps_scalar_tail width rows hc (base+54) (by omega)
    rw [nine] at tail
    change (Q rows base 54).getD 8 0=scalar (base+54) at tail
    have scalar_values : scalar (base+54)=8 ∨ scalar (base+54)=14 ∨ scalar (base+54)=2 := by
      rcases hb with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior_next : ∃ j : Fin 2, ∃ w : Fin 19, ∃ a b c d e f g h k B C D : Fin 2,
    Terminal56SixSixteenTwelveSixteenThirteenNext.ActualProfile
      width rows base j w a b c d e f g h k B C D
  prior49 : ∃ m : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2,
    Terminal49HighTenElevenSeventh.ActualProfile rows base m z a b c d
  width_ten : 10≤width
  q51 : (Q rows base 51).take 9=[6,8,17,16,7,9,12,10,13]
  q52 : (Q rows base 52).take 9=[13,17,15,13,16,9,5,2,7]
  seventh50 : (Q rows base 50).getD 6 0=3 ∨ (Q rows base 50).getD 6 0=12
  eighth50 : (Q rows base 50).getD 7 0=7 ∨ (Q rows base 50).getD 7 0=16
  ninth50 : (Q rows base 50).getD 8 0=6 ∨ (Q rows base 50).getD 8 0=15
  cut51_seven : H rows base 51 7=1
  cut51_eight : H rows base 51 8=1
  cut51_nine : H rows base 51 9=0
  cut52_nine : H rows base 52 9=1
  tenth :
    ((Q rows base 52).getD 9 0=12 ∧ (Q rows base 51).getD 9 0=5 ∧
      H rows base 51 10=1 ∧ (Q rows base 53).getD 8 0=10) ∨
    ((Q rows base 52).getD 9 0=15 ∧ (Q rows base 51).getD 9 0=7 ∧
      H rows base 51 10=0 ∧ (Q rows base 53).getD 8 0=13)

theorem caps_phase56_six_sixteen_twelve_sixteen_high49_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (Q rows base 56).take 3=[14,12,6])
    (h16 : (Q rows base 56).getD 4 0=16)
    (h12 : (Q rows base 56).getD 5 0=12)
    (h61 : (Q rows base 61).getD 4 0=16)
    (h49 : (Q rows base 49).take 3=[10,3,9]) :
    ActualProfile width rows base := by
  obtain ⟨j,w,a9,b9,c9,d9,e8,f8,g8,h8,k7,B7,C7,D7,next⟩ :=
    Terminal56SixSixteenTwelveSixteenThirteenNext.caps_phase56_six_sixteen_twelve_sixteen_thirteen_next_profile
      width rows hc base hb h56 h16 h12 h61
  have hw10 := caps_phase56_six_sixteen_twelve_sixteen_width_ten
    width rows hc base hb h56 h16 h12 h61
  obtain ⟨oldy,olda,oldb,oldc,oldd,fixed49⟩ :=
    Terminal49ThreeNine.caps_phase49_three_nine_profile width rows hc base hb h49
  have fourteen : (Q rows base 53).getD 1 0=14 :=
    take_value _ _ 2 1 (by decide) fixed49.prefix53
  have entry53 : (Q rows base 53).take 4=[12,14,10,11] := by
    rcases next.prior.source53 with first | second
    · have ten : (Q rows base 53).getD 1 0=10 :=
        take_value _ _ 8 1 (by decide) first
      omega
    · simpa only [List.take_take] using congrArg (List.take 4) second
  have highrows := Terminal49HighTenEleven.caps_phase49_ten_eleven_rows
    width rows hc base hb h49 entry53
  have edge49 := phase_edge width rows hc base hb 49 (by decide)
  have edge50 := phase_edge width rows hc base hb 50 (by decide)
  have edge51 := phase_edge width rows hc base hb 51 (by decide)
  have edge52 := phase_edge width rows hc base hb 52 (by decide)
  have ports50 := edge_ports width (base+50) _ _ edge50
  have ports51 := edge_ports width (base+51) _ _ edge51
  have ports52 := edge_ports width (base+52) _ _ edge52
  have q52six : (Q rows base 52).take 6=[13,17,15,13,16,9] := by
    rw [take_succ_getD _ 5 (by rw [ports52.1]; omega),
      highrows.2.2.2.1,next.prior.incoming.sixth52]
    rfl
  obtain ⟨m,z,A,B,C,D,p⟩ :=
    Terminal49HighTenElevenSeventh.caps_phase49_ten_eleven_seventh_profile
      width rows hc base hb h49 entry53 q52six next.prior.incoming.cut52_six
  let U := Terminal49HighTenElevenSeventh.u z.val A.val
  have q50model := p.column.q50.trans p.column.selected.2.1
  have q51model := p.column.q51.trans p.column.selected.2.2.1
  have q52model := p.column.q52.trans p.column.selected.2.2.2.1
  have uval : (Q rows base 50).getD 6 0=U := take_value _ _ 7 6 (by decide) q50model
  have wfive : Terminal49HighTenElevenSeventh.w m.val z.val A.val B.val C.val=5 :=
    (take_value _ _ 7 6 (by decide) q52model).symm.trans next.prior.incoming.seventh52
  change doubled 0 (image51 m.val U B.val) C.val=5 at wfive
  have gate51 := p.column.cut51_link
  rw [p.column.selected.2.2.1] at gate51
  change (image51 m.val U B.val+C.val)/10=1 at gate51
  have ubound : U≤18 := by dsimp only [U,Terminal49HighTenElevenSeventh.u]; omega
  have seven := seventh_selection m.val U B.val C.val
    (Nat.le_of_lt_succ m.isLt) ubound (Nat.le_of_lt_succ B.isLt)
    (Nat.le_of_lt_succ C.isLt) gate51 wfive
  have v12 : Terminal49HighTenElevenSeventh.v m.val z.val A.val B.val=12 := seven.1
  have q51seven : (Q rows base 51).take 7=[6,8,17,16,7,9,12] := by
    simpa only [v12] using q51model
  have val51seven : (Q rows base 51).getD 6 0=12 :=
    take_value _ _ 7 6 (by decide) q51seven
  have cut517 : H rows base 51 7=1 := p.column.ccut.symm.trans seven.2.1
  have l507 : L rows base 50 7=U/10 := by
    have rec := lowCarryAt_succ (Q rows base 50) (leftLow (base+50) (cut (base+50))) 6 (by rw [ports50.1]; omega)
    change L rows base 50 7=((Q rows base 50).getD 6 0+L rows base 50 6)/10 at rec
    rw [uval] at rec
    have bound : L rows base 50 6≤1 := ports50.2.2.2.1 6
    rcases seven.2.2 with first | second <;> omega
  have l517 : L rows base 51 7=1 := by
    have rec := lowCarryAt_succ (Q rows base 51) (leftLow (base+51) (cut (base+51))) 6 (by rw [ports51.1]; omega)
    change L rows base 51 7=((Q rows base 51).getD 6 0+L rows base 51 6)/10 at rec
    rw [val51seven] at rec
    have bound : L rows base 51 6≤1 := ports51.2.2.2.1 6
    omega
  have cell508 := caps_shifted50_reflected width rows hc base hb 7 (by decide) (by omega)
  change (Q rows base 51).getD 7 0=
    reflected ((Q rows base 50).getD 6 0) ((Q rows base 50).getD 7 0)
      (L rows base 50 7) (H rows base 50 8) at cell508
  rw [uval,l507] at cell508
  have cell518 := caps_ordinary51_double width rows hc base hb 7 (by omega)
  rw [l517] at cell518
  have rec517 := highCarryAt_eq (Q rows base 51) (scalarCarry (base+51)) 7 (by rw [ports51.1]; omega)
  change H rows base 51 7=((Q rows base 51).getD 7 0+H rows base 51 8)/10 at rec517
  have gate8 := rec517.symm.trans cut517
  rw [cell508] at gate8
  have targets8 := next.prior.incoming.eighth52
  rw [cell518,cell508] at targets8
  have eight := eighth_selection U ((Q rows base 50).getD 7 0)
    (H rows base 50 8) (H rows base 51 8) seven.2.2
    (getD_bound _ 7 ports50.2.2.1) (ports50.2.2.2.2.1 8)
    (ports51.2.2.2.2.1 8) gate8 targets8
  have val518 : (Q rows base 51).getD 7 0=10 := cell508.trans eight.1
  have cut518 : H rows base 51 8=1 := eight.2.1
  have values508 : (Q rows base 50).getD 7 0=7 ∨ (Q rows base 50).getD 7 0=16 :=
    eight.2.2.1
  have val528 : (Q rows base 52).getD 7 0=2 := by
    rw [cell518,cell508]
    exact eight.2.2.2
  have l508 : L rows base 50 8=((Q rows base 50).getD 7 0)/10 := by
    have rec := lowCarryAt_succ (Q rows base 50) (leftLow (base+50) (cut (base+50))) 7 (by rw [ports50.1]; omega)
    change L rows base 50 8=((Q rows base 50).getD 7 0+L rows base 50 7)/10 at rec
    have bound : L rows base 50 7≤1 := ports50.2.2.2.1 7
    rcases values508 with first | second <;> omega
  have l518 : L rows base 51 8=1 := by
    have rec := lowCarryAt_succ (Q rows base 51) (leftLow (base+51) (cut (base+51))) 7 (by rw [ports51.1]; omega)
    change L rows base 51 8=((Q rows base 51).getD 7 0+L rows base 51 7)/10 at rec
    rw [val518,l517] at rec
    exact rec
  have cell509 := caps_shifted50_reflected width rows hc base hb 8 (by decide) (by omega)
  change (Q rows base 51).getD 8 0=
    reflected ((Q rows base 50).getD 7 0) ((Q rows base 50).getD 8 0)
      (L rows base 50 8) (H rows base 50 9) at cell509
  rw [l508] at cell509
  have cell519 := caps_ordinary51_double width rows hc base hb 8 (by omega)
  rw [l518] at cell519
  have rec518 := highCarryAt_eq (Q rows base 51) (scalarCarry (base+51)) 8 (by rw [ports51.1]; omega)
  change H rows base 51 8=((Q rows base 51).getD 8 0+H rows base 51 9)/10 at rec518
  have gate9 := rec518.symm.trans cut518
  rw [cell509] at gate9
  have targets9 := next.prior.incoming.ninth52
  rw [cell519,cell509] at targets9
  have nine := ninth_selection ((Q rows base 50).getD 7 0) ((Q rows base 50).getD 8 0)
    (H rows base 50 9) (H rows base 51 9) values508
    (getD_bound _ 8 ports50.2.2.1) (ports50.2.2.2.2.1 9)
    (ports51.2.2.2.2.1 9) gate9 targets9
  have chosen9 : (Q rows base 52).getD 8 0=7 ∧ (Q rows base 51).getD 8 0=13 ∧
      H rows base 51 9=0 ∧
      ((Q rows base 50).getD 8 0=6 ∨ (Q rows base 50).getD 8 0=15) := by
    rcases nine with good | bad
    · refine ⟨?_,cell509.trans good.2.1,good.2.2.1,good.2.2.2⟩
      rw [cell519,cell509]
      exact good.1
    · have cut519 : H rows base 51 9=1 := bad.2.2.1
      have xseven : (Q rows base 50).getD 7 0=7 := bad.2.2.2.1
      have znine : (Q rows base 50).getD 8 0=9 := bad.2.2.2.2.1
      have cut509 : H rows base 50 9=1 := bad.2.2.2.2.2
      have low509 : L rows base 50 9=0 := by
        have rec := lowCarryAt_succ (Q rows base 50) (leftLow (base+50) (cut (base+50))) 8 (by rw [ports50.1]; omega)
        change L rows base 50 9=((Q rows base 50).getD 8 0+L rows base 50 8)/10 at rec
        rw [znine,l508,xseven] at rec
        exact rec
      have prev50 : highDigitAt (Q rows base 50) (scalarCarry (base+50)) 8=0 := by
        rw [highDigitAt_eq _ _ 8 (by rw [ports50.1]; omega),znine,cut509]
      have phase49 : base+50-1=base+49 := by omega
      have phase51 : (base+50+1)%240=base+51 := by omega
      exact False.elim (ShiftedColumnTrap.shifted_no_trap
        width (base+50) (Q rows base 49) (Q rows base 50) (Q rows base 51)
        (by simpa only [phase49] using edge49) edge50
        (by rw [phase49]; rcases hb with rfl | rfl | rfl <;> decide)
        (by rw [phase49]; rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        9 (by decide) (by omega) low509 cut509
        (by simpa only [phase51] using cut519) prev50)
  have val529 : (Q rows base 52).getD 8 0=7 := chosen9.1
  have val519 : (Q rows base 51).getD 8 0=13 := chosen9.2.1
  have cut519 : H rows base 51 9=0 := chosen9.2.2.1
  have values509 : (Q rows base 50).getD 8 0=6 ∨ (Q rows base 50).getD 8 0=15 :=
    chosen9.2.2.2
  have low519 : L rows base 51 9=1 := by
    have rec := lowCarryAt_succ (Q rows base 51) (leftLow (base+51) (cut (base+51))) 8 (by rw [ports51.1]; omega)
    change L rows base 51 9=((Q rows base 51).getD 8 0+L rows base 51 8)/10 at rec
    rw [val519,l518] at rec
    exact rec
  have low529 : L rows base 52 9=0 := by
    have rec := lowCarryAt_succ (Q rows base 52) (leftLow (base+52) (cut (base+52))) 8 (by rw [ports52.1]; omega)
    change L rows base 52 9=((Q rows base 52).getD 8 0+L rows base 52 8)/10 at rec
    rw [val529] at rec
    have bound : L rows base 52 8≤1 := ports52.2.2.2.1 8
    omega
  have cell5010 := caps_shifted50_reflected width rows hc base hb 9 (by decide) (by omega)
  have lower5110 : 5≤(Q rows base 51).getD 9 0 := by
    rw [cell5010]
    exact shifted_tenth_lower _ _ _ _ values509 (getD_bound _ 9 ports50.2.2.1)
      (ports50.2.2.2.2.1 10)
  have cell5110 := caps_ordinary51_double width rows hc base hb 9 (by omega)
  rw [low519] at cell5110
  have rec519 := highCarryAt_eq (Q rows base 51) (scalarCarry (base+51)) 9 (by rw [ports51.1]; omega)
  change H rows base 51 9=((Q rows base 51).getD 9 0+H rows base 51 10)/10 at rec519
  have gate10 := rec519.symm.trans cut519
  have cell529 := caps_moving52_reflected width rows hc base hb 8 (by omega)
  change (Q rows base 53).getD 8 0=
    ((Q rows base 52).getD 9 0+L rows base 52 9)%10+
      ((Q rows base 52).getD 8 0+((Q rows base 52).getD 9 0+H rows base 52 10)/10)%10 at cell529
  rw [val529,low529] at cell529
  change (Q rows base 53).getD 8 0=
    reflected 7 ((Q rows base 52).getD 9 0) 0 (H rows base 52 10) at cell529
  have targets53 : (Q rows base 53).getD 8 0=10 ∨ (Q rows base 53).getD 8 0=13 := by
    rcases next.selected with first | second
    · exact Or.inl (next.wval.symm.trans first.1)
    · exact Or.inr (next.wval.symm.trans second.1)
  rw [cell529] at targets53
  have ten := tenth_selection ((Q rows base 51).getD 9 0) (H rows base 51 10)
    ((Q rows base 52).getD 9 0) (H rows base 52 10)
    (getD_bound _ 9 ports51.2.2.1) (ports51.2.2.2.2.1 10)
    (getD_bound _ 9 ports52.2.2.1) (ports52.2.2.2.2.1 10)
    lower5110 gate10 cell5110 targets53
  have tenActual :
      ((Q rows base 52).getD 9 0=12 ∧ (Q rows base 51).getD 9 0=5 ∧
        H rows base 51 10=1 ∧ (Q rows base 53).getD 8 0=10) ∨
      ((Q rows base 52).getD 9 0=15 ∧ (Q rows base 51).getD 9 0=7 ∧
        H rows base 51 10=0 ∧ (Q rows base 53).getD 8 0=13) := by
    rcases ten with first | second
    · exact Or.inl ⟨first.1,first.2.1,first.2.2.1,cell529.trans first.2.2.2⟩
    · exact Or.inr ⟨second.1,second.2.1,second.2.2.1,cell529.trans second.2.2.2⟩
  have cut529 : H rows base 52 9=1 := by
    have rec := highCarryAt_eq (Q rows base 52) (scalarCarry (base+52)) 9 (by rw [ports52.1]; omega)
    change H rows base 52 9=((Q rows base 52).getD 9 0+H rows base 52 10)/10 at rec
    have bound : H rows base 52 10≤1 := ports52.2.2.2.2.1 10
    rcases tenActual with first | second <;> omega
  have q51eight : (Q rows base 51).take 8=[6,8,17,16,7,9,12,10] := by
    rw [take_succ_getD _ 7 (by rw [ports51.1]; omega),q51seven,val518]
    rfl
  have q51nine : (Q rows base 51).take 9=[6,8,17,16,7,9,12,10,13] := by
    rw [take_succ_getD _ 8 (by rw [ports51.1]; omega),q51eight,val519]
    rfl
  have q52seven : (Q rows base 52).take 7=[13,17,15,13,16,9,5] := by
    rw [take_succ_getD _ 6 (by rw [ports52.1]; omega),q52six,next.prior.incoming.seventh52]
    rfl
  have q52eight : (Q rows base 52).take 8=[13,17,15,13,16,9,5,2] := by
    rw [take_succ_getD _ 7 (by rw [ports52.1]; omega),q52seven,val528]
    rfl
  have q52nine : (Q rows base 52).take 9=[13,17,15,13,16,9,5,2,7] := by
    rw [take_succ_getD _ 8 (by rw [ports52.1]; omega),q52eight,val529]
    rfl
  exact {
    prior_next := ⟨j,w,a9,b9,c9,d9,e8,f8,g8,h8,k7,B7,C7,D7,next⟩
    prior49 := ⟨m,z,A,B,C,D,p⟩
    width_ten := hw10
    q51 := q51nine
    q52 := q52nine
    seventh50 := by simpa only [uval] using seven.2.2
    eighth50 := values508
    ninth50 := values509
    cut51_seven := cut517
    cut51_eight := cut518
    cut51_nine := cut519
    cut52_nine := cut529
    tenth := tenActual }

#print axioms caps_shifted50_reflected
#print axioms caps_ordinary51_double
#print axioms caps_phase56_six_sixteen_twelve_sixteen_width_ten
#print axioms caps_phase56_six_sixteen_twelve_sixteen_high49_incoming_profile
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenHigh49Incoming
