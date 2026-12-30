import P196.W20ScalarT240.Terminal56SixSixteenTwelveSevenClosedAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveThreeSeventhsActual
import P196.W20ScalarT240.Terminal61EightSixteenTwelveClosedActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveSevenClosed
open ColumnNormalization Terminal56SixSixteenTwelveHigh61
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev phase_lt := p196TwelveHelper1
private abbrev take_value := p196TwelveHelper4
private abbrev actual_cut := p196TwelveHelper6

private theorem future_sum
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (z : Fin 19) (a b c d e f k : Fin 2)
    (p : Terminal56SixSixteenTwelveHigh61.ActualProfile width rows base z a b c d e f k) :
    ((row57 z a b).getD 5 0+c.val)/10+
      ((row59 z a b c d).getD 5 0+e.val)/10=1 := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) p.width_seven
  have cut57 := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
    5 hw6 _ p.q57 c p.ccut
  have cut59 := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
    5 hw6 _ p.q59 e p.ecut
  obtain ⟨cu,cy,ct,cA,cB,cC,cD,cE,cF,cG,cH,carry⟩ := p.carry
  simpa only [cut57,cut59] using (carry.twelve h12).1

private theorem small_twelve_thirteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (port : (rows.getD (base+61) []).getD 4 0∈[8,9,10,12,13]) : False := by
  have choice : (rows.getD (base+61) []).getD 4 0∈[8,9,10] ∨
      (rows.getD (base+61) []).getD 4 0=12 ∨
      (rows.getD (base+61) []).getD 4 0=13 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] using port
  rcases choice with small | twelve | thirteen
  · exact Terminal56SixSixteenTwelveSmall61.caps_phase56_six_sixteen_twelve_small61_excluded
      width rows hc base hb h56 h16 h12 small
  · obtain ⟨z,a,b,c,d,e,f,k,p⟩ :=
      caps_phase56_six_sixteen_twelve_high61_profile width rows hc base hb h56 h16 h12
    obtain ⟨cu,cy,ct,cA,cB,cC,cD,cE,cF,cG,cH,carry⟩ := p.carry
    obtain ⟨w,x,l,m,n,o,high⟩ := p.high61
    have w16 : w.val=16 := high.wval.trans (carry.twelve h12).2.1
    have x12 : x.val=12 := high.xval.trans twelve
    have entry := high.q61
    rw [w16,x12] at entry
    exact Terminal61EightSixteenTwelveClosed.caps_phase61_eight_sixteen_twelve_excluded
      width rows hc base hb entry ⟨w,x,k,l,m,n,o,high⟩
  · have dead : (rows.getD (base+61) []).getD 4 0∈[13,17,18] := by
      simpa only [thirteen] using (by decide : 13∈[13,17,18])
    exact Terminal61EightHighDeadFifths.caps_phase56_six_sixteen_twelve_dead_fifths_excluded
      width rows hc base hb h56 h16 h12 dead

theorem caps_phase56_six_sixteen_twelve_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hSeven : (rows.getD (base+55) []).getD 6 0=7) : False := by
  obtain ⟨z,a,b,c,d,e,f,k,p⟩ :=
    caps_phase56_six_sixteen_twelve_high61_profile width rows hc base hb h56 h16 h12
  have hz : z=(7 : Fin 19) := Fin.ext (p.zval.trans hSeven)
  subst z
  have sum := future_sum width rows hc base hb h12 7 a b c d e f k p
  have range := seven_range a b c d e f sum
  have value := take_value _ _ 5 4 (by decide) p.q61
  have actualRange : (rows.getD (base+61) []).getD 4 0∈[8,9,10,12,13] := by
    simpa only [value] using range
  exact small_twelve_thirteen_excluded width rows hc base hb h56 h16 h12 actualRange

theorem caps_phase56_six_sixteen_twelve_three_cut55_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hThree : (rows.getD (base+55) []).getD 6 0=3) :
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=1 := by
  obtain ⟨z,a,b,c,d,e,f,k,p⟩ :=
    caps_phase56_six_sixteen_twelve_high61_profile width rows hc base hb h56 h16 h12
  have hz : z=(3 : Fin 19) := Fin.ext (p.zval.trans hThree)
  subst z
  have casesA : a.val=0 ∨ a.val=1 := by omega
  rcases casesA with zero | one
  · have ea : a=(0 : Fin 2) := Fin.ext zero
    subst a
    have sum := future_sum width rows hc base hb h12 3 0 b c d e f k p
    have range := three_zero_range b c d e f sum
    have value := take_value _ _ 5 4 (by decide) p.q61
    have actualRange : (rows.getD (base+61) []).getD 4 0∈[8,9,10,12,13] := by
      simpa only [value] using range
    exact False.elim (small_twelve_thirteen_excluded
      width rows hc base hb h56 h16 h12 actualRange)
  · exact p.acut.symm.trans one

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ (j : Fin 3) (x : Fin 19) (a b c A C : Fin 2) (y t z : Nat),
    Terminal56SixSixteenTwelveThreeSevenths.ActualProfile width rows base j x a b c A C y t z
  seventh55 : (rows.getD (base+55) []).getD 6 0∈[3,8]
  three_cut55 : (rows.getD (base+55) []).getD 6 0=3 →
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=1
  eight_cut55 : (rows.getD (base+55) []).getD 6 0=8 →
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0
  q57 : (rows.getD (base+57) []).take 6=[8,9,7,8,10,10]

theorem caps_phase56_six_sixteen_twelve_two_sevenths_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    ActualProfile width rows base := by
  have prior := Terminal56SixSixteenTwelveThreeSevenths.caps_phase56_six_sixteen_twelve_three_sevenths_source_profile
    width rows hc base hb h56 h16 h12
  obtain ⟨j,x,a53,b54,c55,A53,C54,y,t,z,p⟩ := prior
  have notSeven : (rows.getD (base+55) []).getD 6 0≠7 := by
    intro hSeven
    exact caps_phase56_six_sixteen_twelve_seven_excluded
      width rows hc base hb h56 h16 h12 hSeven
  have values : (rows.getD (base+55) []).getD 6 0∈[3,8] := by
    have old := p.future.seventh55
    simp only [List.mem_cons,List.not_mem_nil,or_false] at old ⊢
    omega
  have cutThree := caps_phase56_six_sixteen_twelve_three_cut55_one
    width rows hc base hb h56 h16 h12
  have cutEight := p.future.prior.eight_cut55
  obtain ⟨Z,a,b,c,d,e,f,k,high⟩ :=
    caps_phase56_six_sixteen_twelve_high61_profile width rows hc base hb h56 h16 h12
  have sourceValues : Z.val=3 ∨ Z.val=8 := by
    simpa only [high.zval,List.mem_cons,List.not_mem_nil,or_false] using values
  have row57literal : (rows.getD (base+57) []).take 6=[8,9,7,8,10,10] := by
    rcases sourceValues with three | eight
    · have hThree : (rows.getD (base+55) []).getD 6 0=3 := high.zval.symm.trans three
      have hz : Z=(3 : Fin 19) := Fin.ext three
      have ha : a=(1 : Fin 2) := Fin.ext (high.acut.trans (cutThree hThree))
      have image := high.q57
      rw [hz,ha] at image
      exact image.trans (three_one_row57 b)
    · have hEight : (rows.getD (base+55) []).getD 6 0=8 := high.zval.symm.trans eight
      have hz : Z=(8 : Fin 19) := Fin.ext eight
      have ha : a=(0 : Fin 2) := Fin.ext (high.acut.trans (cutEight hEight))
      have image := high.q57
      rw [hz,ha] at image
      exact image.trans (eight_zero_row57 b)
  exact {
    prior := ⟨j,x,a53,b54,c55,A53,C54,y,t,z,p⟩
    seventh55 := values
    three_cut55 := cutThree
    eight_cut55 := cutEight
    q57 := row57literal }

#print axioms caps_phase56_six_sixteen_twelve_seven_excluded
#print axioms caps_phase56_six_sixteen_twelve_three_cut55_one
#print axioms caps_phase56_six_sixteen_twelve_two_sevenths_profile
end W20ScalarT240.Terminal56SixSixteenTwelveSevenClosed
