import P196.W20ScalarT240.Terminal56SixSixteenTwelveExact57Algebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSevenClosedActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveExact57
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev phase_lt := p196TwelveHelper1
private abbrev take_value := p196TwelveHelper4
private abbrev actual_cut := p196TwelveHelper6

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (c d e f : Fin 2) : Prop where
  prior : Terminal56SixSixteenTwelveSevenClosed.ActualProfile width rows base
  high : ∃ (z : Fin 19) (a b k : Fin 2),
    Terminal56SixSixteenTwelveHigh61.ActualProfile width rows base z a b c d e f k
  ccut : c.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6
  dcut : d.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  ecut : e.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6
  fcut : f.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6
  q58 : (rows.getD (base+58) []).take 6=[16,18,14,17,1,1+c.val]
  q59 : (rows.getD (base+59) []).take 6=[15,16,14,13,9,2+c.val]
  q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,9,5+2*c.val+e.val]
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,14+2*c.val+e.val]
  cut57_five : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1
  cut59_five : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0
  cut60_five : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5=0
  ports : (c.val=0 ∧ e.val=0 ∧ (rows.getD (base+61) []).getD 4 0=14) ∨
    (c.val=0 ∧ e.val=1 ∧ (rows.getD (base+61) []).getD 4 0=15) ∨
    (c.val=1 ∧ e.val=0 ∧ (rows.getD (base+61) []).getD 4 0=16)

theorem caps_phase56_six_sixteen_twelve_exact57_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    ∃ c d e f : Fin 2, ActualProfile width rows base c d e f := by
  have prior := Terminal56SixSixteenTwelveSevenClosed.caps_phase56_six_sixteen_twelve_two_sevenths_profile
    width rows hc base hb h56 h16 h12
  obtain ⟨z,a,b,c,d,e,f,k,high⟩ :=
    Terminal56SixSixteenTwelveHigh61.caps_phase56_six_sixteen_twelve_high61_profile
      width rows hc base hb h56 h16 h12
  have model57 : Terminal56SixSixteenTwelveHigh61.row57 z a b=[8,9,7,8,10,10] :=
    high.q57.symm.trans prior.q57
  have model58 : Terminal56SixSixteenTwelveHigh61.row58 z a b c=row58 c := by
    unfold Terminal56SixSixteenTwelveHigh61.row58 row58
    rw [model57]
  have model59 : Terminal56SixSixteenTwelveHigh61.row59 z a b c d=row59 c d := by
    unfold Terminal56SixSixteenTwelveHigh61.row59 row59
    rw [model58]
  have model60 : Terminal56SixSixteenTwelveHigh61.row60 z a b c d e=row60 c d e := by
    unfold Terminal56SixSixteenTwelveHigh61.row60 row60
    rw [model59]
  have model61 : Terminal56SixSixteenTwelveHigh61.row61 z a b c d e f=row61 c d e f := by
    unfold Terminal56SixSixteenTwelveHigh61.row61 row61
    rw [model60]
  have trace := exact_trace c d e f
  have q58 := high.q58.trans (model58.trans trace.1)
  have q59 := high.q59.trans (model59.trans trace.2.1)
  have q60 := high.q60.trans (model60.trans trace.2.2.1)
  have q61 := high.q61.trans (model61.trans trace.2.2.2)
  have x61 : (rows.getD (base+61) []).getD 4 0=14+2*c.val+e.val :=
    take_value _ _ 5 4 (by decide) q61
  have notSeventeen : 14+2*c.val+e.val≠17 := by
    intro h17
    have dead : (rows.getD (base+61) []).getD 4 0∈[13,17,18] := by
      rw [x61,h17]
      decide
    exact Terminal61EightHighDeadFifths.caps_phase56_six_sixteen_twelve_dead_fifths_excluded
      width rows hc base hb h56 h16 h12 dead
  have ports := surviving_ports c e notSeventeen
  have actualPorts :
      (c.val=0 ∧ e.val=0 ∧ (rows.getD (base+61) []).getD 4 0=14) ∨
      (c.val=0 ∧ e.val=1 ∧ (rows.getD (base+61) []).getD 4 0=15) ∨
      (c.val=1 ∧ e.val=0 ∧ (rows.getD (base+61) []).getD 4 0=16) := by
    simpa only [x61] using ports
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) high.width_seven
  have cut57 := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
    5 hw6 _ prior.q57 c high.ccut
  have cut59 := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
    5 hw6 _ q59 e high.ecut
  have cut60 := actual_cut width rows hc (base+60) (phase_lt base 60 hb (by decide))
    5 hw6 _ q60 f high.fcut
  have cuts := internal_cuts c e f
  have cut57five : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1 :=
    cut57.trans cuts.1
  have cut59five : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0 :=
    cut59.trans cuts.2.1
  have cut60five : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 5=0 :=
    cut60.trans cuts.2.2
  exact ⟨c,d,e,f,{
    prior := prior
    high := ⟨z,a,b,k,high⟩
    ccut := high.ccut
    dcut := high.dcut
    ecut := high.ecut
    fcut := high.fcut
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    cut57_five := cut57five
    cut59_five := cut59five
    cut60_five := cut60five
    ports := actualPorts }⟩

theorem caps_phase56_six_sixteen_twelve_three_fifths61
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    (rows.getD (base+61) []).getD 4 0∈[14,15,16] := by
  obtain ⟨c,d,e,f,p⟩ := caps_phase56_six_sixteen_twelve_exact57_profile
    width rows hc base hb h56 h16 h12
  have ports := p.ports
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases ports with h | h | h
  · exact Or.inl h.2.2
  · exact Or.inr (Or.inl h.2.2)
  · exact Or.inr (Or.inr h.2.2)

#print axioms caps_phase56_six_sixteen_twelve_exact57_profile
#print axioms caps_phase56_six_sixteen_twelve_three_fifths61
end W20ScalarT240.Terminal56SixSixteenTwelveExact57
