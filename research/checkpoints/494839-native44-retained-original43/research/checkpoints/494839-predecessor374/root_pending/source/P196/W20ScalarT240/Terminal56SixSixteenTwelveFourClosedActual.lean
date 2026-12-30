import P196.W20ScalarT240.Terminal56SixSixteenTwelveFourClosedAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveTwoClosed
import P196.W20ScalarT240.Terminal61EightHighDeadFifthsActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveFourClosed
open ColumnNormalization Terminal56SixSixteenTwelveHigh61
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev phase_lt := p196TwelveHelper1
private abbrev take_value := p196TwelveHelper4
private abbrev actual_cut := p196TwelveHelper6

private theorem future_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (z : Fin 19) (a b c d e f k : Fin 2)
    (p : Terminal56SixSixteenTwelveHigh61.ActualProfile width rows base z a b c d e f k) :
    (((row57 z a b).getD 5 0+c.val)/10+
      ((row59 z a b c d).getD 5 0+e.val)/10=1) ∧
    (((row57 z a b).getD 5 0+c.val)/10=0 ∨
      ((row60 z a b c d e).getD 5 0+f.val)/10=0) := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) p.width_seven
  have cut57 := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
    5 hw6 _ p.q57 c p.ccut
  have cut59 := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
    5 hw6 _ p.q59 e p.ecut
  have cut60 := actual_cut width rows hc (base+60) (phase_lt base 60 hb (by decide))
    5 hw6 _ p.q60 f p.fcut
  obtain ⟨cu,cy,ct,cA,cB,cC,cD,cE,cF,cG,cH,carry⟩ := p.carry
  have cuts := carry.twelve h12
  exact ⟨by simpa only [cut57,cut59] using cuts.1,
    by simpa only [cut57,cut60] using cuts.2.2⟩

private theorem eighteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (literal61 : (rows.getD (base+61) []).take 5=[7,6,8,16,18]) : False := by
  have value := take_value _ _ 5 4 (by decide) literal61
  have dead : (rows.getD (base+61) []).getD 4 0∈[13,17,18] := by
    simpa only [value] using (by decide : 18∈[13,17,18])
  exact Terminal61EightHighDeadFifths.caps_phase56_six_sixteen_twelve_dead_fifths_excluded
    width rows hc base hb h56 h16 h12 dead

theorem caps_phase56_six_sixteen_twelve_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hFour : (rows.getD (base+55) []).getD 6 0=4) : False := by
  obtain ⟨z,a,b,c,d,e,f,k,p⟩ :=
    caps_phase56_six_sixteen_twelve_high61_profile width rows hc base hb h56 h16 h12
  have hz : z=(4 : Fin 19) := Fin.ext (p.zval.trans hFour)
  subst z
  have cuts := future_cuts width rows hc base hb h12 4 a b c d e f k p
  have literal61 := p.q61.trans (four_port a b c d e f cuts.1 cuts.2)
  exact eighteen_excluded width rows hc base hb h56 h16 h12 literal61

theorem caps_phase56_six_sixteen_twelve_eight_cut55_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hEight : (rows.getD (base+55) []).getD 6 0=8) :
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0 := by
  obtain ⟨z,a,b,c,d,e,f,k,p⟩ :=
    caps_phase56_six_sixteen_twelve_high61_profile width rows hc base hb h56 h16 h12
  have hz : z=(8 : Fin 19) := Fin.ext (p.zval.trans hEight)
  subst z
  have casesA : a.val=0 ∨ a.val=1 := by omega
  rcases casesA with zero | one
  · exact p.acut.symm.trans zero
  · have ea : a=(1 : Fin 2) := Fin.ext one
    subst a
    have cuts := future_cuts width rows hc base hb h12 8 1 b c d e f k p
    have literal61 := p.q61.trans (eight_one_port b c d e f cuts.1 cuts.2)
    exact False.elim (eighteen_excluded width rows hc base hb h56 h16 h12 literal61)

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenTwelveTwoClosed.ActualProfile width rows base
  seventh55 : (rows.getD (base+55) []).getD 6 0∈[0,3,5,7,8]
  eight_cut55 : (rows.getD (base+55) []).getD 6 0=8 →
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0

theorem caps_phase56_six_sixteen_twelve_four_removed_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    ActualProfile width rows base := by
  have prior := Terminal56SixSixteenTwelveTwoClosed.caps_phase56_six_sixteen_twelve_refined_profile
    width rows hc base hb h56 h16 h12
  have notFour : (rows.getD (base+55) []).getD 6 0≠4 := by
    intro hFour
    exact caps_phase56_six_sixteen_twelve_four_excluded
      width rows hc base hb h56 h16 h12 hFour
  have values : (rows.getD (base+55) []).getD 6 0∈[0,3,5,7,8] := by
    have old := prior.seventh55
    simp only [List.mem_cons,List.not_mem_nil,or_false] at old ⊢
    omega
  exact {
    prior := prior
    seventh55 := values
    eight_cut55 := fun hEight =>
      caps_phase56_six_sixteen_twelve_eight_cut55_zero
        width rows hc base hb h56 h16 h12 hEight }

#print axioms caps_phase56_six_sixteen_twelve_four_excluded
#print axioms caps_phase56_six_sixteen_twelve_eight_cut55_zero
#print axioms caps_phase56_six_sixteen_twelve_four_removed_profile
end W20ScalarT240.Terminal56SixSixteenTwelveFourClosed
