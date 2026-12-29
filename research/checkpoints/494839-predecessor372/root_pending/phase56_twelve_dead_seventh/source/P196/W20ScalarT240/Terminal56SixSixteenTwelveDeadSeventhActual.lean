import P196.W20ScalarT240.Terminal56SixSixteenTwelveDeadSeventhAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveHigh61Actual

namespace W20ScalarT240.Terminal56SixSixteenTwelveDeadSeventh
open ColumnNormalization Terminal56SixSixteenTwelveHigh61
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev phase_lt := p196TwelveHelper1
private abbrev actual_cut := p196TwelveHelper6

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ (z : Fin 19) (a b c d e f k : Fin 2),
    Terminal56SixSixteenTwelveHigh61.ActualProfile width rows base z a b c d e f k
  seventh55 : (rows.getD (base+55) []).getD 6 0∈[0,2,3,4,5,7,8]

theorem caps_phase56_six_sixteen_twelve_dead_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    ActualProfile width rows base := by
  obtain ⟨z,a,b,c,d,e,f,k,p⟩ :=
    caps_phase56_six_sixteen_twelve_high61_profile width rows hc base hb h56 h16 h12
  have hw7 := p.width_seven
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) hw7
  have cut55 := actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
    6 hw7 _ p.q55 a p.acut
  have gate55 : (z.val+a.val)/10=0 := cut55.symm.trans p.cut55_six
  have cut57 := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
    5 hw6 _ p.q57 c p.ccut
  have cut59 := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
    5 hw6 _ p.q59 e p.ecut
  have cut60 := actual_cut width rows hc (base+60) (phase_lt base 60 hb (by decide))
    5 hw6 _ p.q60 f p.fcut
  have cut61 := actual_cut width rows hc (base+61) (phase_lt base 61 hb (by decide))
    4 hw5 _ p.q61 k p.kcut
  obtain ⟨cu,cy,ct,cA,cB,cC,cD,cE,cF,cG,cH,carry⟩ := p.carry
  have cuts := carry.twelve h12
  have sum : ((row57 z a b).getD 5 0+c.val)/10+
      ((row59 z a b c d).getD 5 0+e.val)/10=1 := by
    simpa only [cut57,cut59] using cuts.1
  have corner : ((row57 z a b).getD 5 0+c.val)/10=0 ∨
      ((row60 z a b c d e).getD 5 0+f.val)/10=0 := by
    simpa only [cut57,cut60] using cuts.2.2
  have one61 : ((row61 z a b c d e f).getD 4 0+k.val)/10=1 :=
    cut61.symm.trans p.cut61_four
  have notOne : z.val≠1 := by
    intro hz
    have ez : z=(1 : Fin 19) := Fin.ext hz
    subst z
    exact one_excluded a b c d e f k sum one61
  have notSix : z.val≠6 := by
    intro hz
    have ez : z=(6 : Fin 19) := Fin.ext hz
    subst z
    exact six_excluded a b c d e sum
  have notNine : z.val≠9 := by
    intro hz
    have ez : z=(9 : Fin 19) := Fin.ext hz
    subst z
    have azero : a=(0 : Fin 2) := Fin.ext (by
      have ha := a.isLt
      change (9+a.val)/10=0 at gate55
      omega)
    subst a
    exact nine_corner_excluded b c d e f corner
  have upper : z.val≤9 := by omega
  have selected : z.val∈[0,2,3,4,5,7,8] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact {
    prior := ⟨z,a,b,c,d,e,f,k,p⟩
    seventh55 := by simpa only [p.zval] using selected }

theorem caps_phase56_six_sixteen_twelve_seventh55_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    (rows.getD (base+55) []).getD 6 0∈[0,2,3,4,5,7,8] :=
  (caps_phase56_six_sixteen_twelve_dead_seventh_profile
    width rows hc base hb h56 h16 h12).seventh55

#print axioms caps_phase56_six_sixteen_twelve_dead_seventh_profile
#print axioms caps_phase56_six_sixteen_twelve_seventh55_values
end W20ScalarT240.Terminal56SixSixteenTwelveDeadSeventh
