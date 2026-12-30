import P196.W20ScalarT240.Terminal61EightHighDeadFifthsAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveHigh61Actual

namespace W20ScalarT240.Terminal61EightHighDeadFifths
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev take_value := p196TwelveHelper4

theorem caps_phase61_sixteen_dead_fifths_excluded
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (history : ∃ (w x : Fin 19) (a b c d k : Fin 2),
      Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k)
    (fourth : (rows.getD (base+61) []).getD 3 0=16)
    (fifth : (rows.getD (base+61) []).getD 4 0∈[13,17,18]) : False := by
  obtain ⟨w,x,a,b,c,d,k,p⟩ := history
  have w16 : w=(16 : Fin 19) := Fin.ext (p.wval.trans fourth)
  subst w
  have hx : x.val∈[13,17,18] := by simpa only [p.xval] using fifth
  have nine : (rows.getD (base+65) []).getD 2 0=9 :=
    (take_value _ _ 4 2 (by decide) p.q65).trans (third_nine x a b c d hx)
  have selected := p.selected
  simp only [Terminal61EightHighFifth.Selection,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at selected
  omega

theorem caps_phase56_six_sixteen_twelve_dead_fifths_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (fifth : (rows.getD (base+61) []).getD 4 0∈[13,17,18]) : False := by
  obtain ⟨z,a,b,c,d,e,f,k,p⟩ :=
    Terminal56SixSixteenTwelveHigh61.caps_phase56_six_sixteen_twelve_high61_profile
      width rows hc base hb h56 h16 h12
  obtain ⟨w,x,l,m,n,o,h⟩ := p.high61
  have selected := h.selected
  rw [p.cut61_four,p.third65] at selected
  have fourth : (rows.getD (base+61) []).getD 3 0=16 := by
    simp only [Terminal61EightHighFifth.Selection,List.mem_cons,
      List.not_mem_nil,or_false,Prod.mk.injEq] at selected
    omega
  exact caps_phase61_sixteen_dead_fifths_excluded width rows base
    ⟨w,x,k,l,m,n,o,h⟩ fourth fifth

#print axioms caps_phase61_sixteen_dead_fifths_excluded
#print axioms caps_phase56_six_sixteen_twelve_dead_fifths_excluded
end W20ScalarT240.Terminal61EightHighDeadFifths
