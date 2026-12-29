import P196.W20ScalarT240.Terminal56SixSixteenTwelveSmall61Algebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveFourClosedActual
import P196.W20ScalarT240.Terminal61EightSixteenTenSixthActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveSmall61
open ColumnNormalization Terminal56SixSixteenTwelveHigh61
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev phase_lt := p196TwelveHelper1
private abbrev take_value := p196TwelveHelper4
private abbrev actual_cut := p196TwelveHelper6

theorem caps_phase56_six_sixteen_twelve_q60
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    (rows.getD (base+60) []).take 4=[11,14,10,7] := by
  obtain ⟨u,y,t,a,b,c,d,e,f,g,h,p⟩ :=
    Terminal57EightHighCarryProjection.caps_phase56_six_sixteen_high_carry_profile
      width rows hc base hb h56 h16
  have hy := Terminal57EightHighCarryProjection.source_twelve
    _ _ _ _ p.prior.sixth_port (p.prior.uval.trans h12)
  have ey : y=(10 : Fin 19) := Fin.ext hy
  have sum : a.val+c.val=1 := by
    simpa only [p.prior.acut,p.prior.ccut] using (p.twelve h12).1
  have cropped := congrArg (List.take 4) p.prior.q60
  have image : (rows.getD (base+60) []).take 4=
      (Terminal57EightFifth.row60 10 a b c).take 4 := by
    simpa only [List.take_take,ey,Nat.min_eq_left (by decide : 4≤5)] using cropped
  exact image.trans (prefix60 a b c sum)

theorem caps_phase56_six_sixteen_twelve_small61_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hSmall : (rows.getD (base+61) []).getD 4 0∈[8,9,10]) : False := by
  have q60 := caps_phase56_six_sixteen_twelve_q60 width rows hc base hb h56 h16 h12
  obtain ⟨z,a,b,c,d,e,f,k,p⟩ :=
    caps_phase56_six_sixteen_twelve_high61_profile width rows hc base hb h56 h16 h12
  obtain ⟨cu,cy,ct,cA,cB,cC,cD,cE,cF,cG,cH,carry⟩ := p.carry
  obtain ⟨w,x,l,m,n,o,h⟩ := p.high61
  have hw : w.val=16 := h.wval.trans (carry.twelve h12).2.1
  have history : ∃ (W X : Fin 19) (A B C D K : Fin 2),
      Terminal61EightHighFifth.ActualProfile width rows base W X A B C D K :=
    ⟨w,x,k,l,m,n,o,h⟩
  have hxSmall : x.val=8 ∨ x.val=9 ∨ x.val=10 := by
    simpa only [h.xval,List.mem_cons,List.not_mem_nil,or_false] using hSmall
  rcases hxSmall with hx | hx | hx
  · have cut := h.cut61four
    rw [p.cut61_four,hx] at cut
    have bound := k.isLt
    omega
  · have q61 := h.q61
    rw [hw,hx] at q61
    have cut := h.cut61four
    rw [p.cut61_four,hx] at cut
    have one : k.val=1 := by
      have bound := k.isLt
      omega
    exact Terminal60SevenNineTenUpper.caps_phase60_seven_phase61_nine_excluded
      width rows hc base hb q60 q61 (h.acut.symm.trans one) history
  · have q61 := h.q61
    rw [hw,hx] at q61
    exact Terminal61EightSixteenTenSixth.caps_phase60_seven_phase61_ten_excluded
      width rows hc base hb q60 q61 history

theorem caps_phase56_six_sixteen_twelve_zero_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hSmall : (rows.getD (base+55) []).getD 6 0∈[0,5]) : False := by
  obtain ⟨z,a,b,c,d,e,f,k,p⟩ :=
    caps_phase56_six_sixteen_twelve_high61_profile width rows hc base hb h56 h16 h12
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) p.width_seven
  have cut57 := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
    5 hw6 _ p.q57 c p.ccut
  have cut59 := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
    5 hw6 _ p.q59 e p.ecut
  obtain ⟨cu,cy,ct,cA,cB,cC,cD,cE,cF,cG,cH,carry⟩ := p.carry
  have sum : ((row57 z a b).getD 5 0+c.val)/10+
      ((row59 z a b c d).getD 5 0+e.val)/10=1 := by
    simpa only [cut57,cut59] using (carry.twelve h12).1
  have hz : z.val=0 ∨ z.val=5 := by
    simpa only [p.zval,List.mem_cons,List.not_mem_nil,or_false] using hSmall
  have small : (row61 z a b c d e f).getD 4 0∈[8,9,10] := by
    rcases hz with hz | hz
    · have ez : z=smallSource 0 := Fin.ext hz
      subst z
      exact zero_five_range 0 a b c d e f sum
    · have ez : z=smallSource 1 := Fin.ext hz
      subst z
      exact zero_five_range 1 a b c d e f sum
  have value := take_value _ _ 5 4 (by decide) p.q61
  have actualSmall : (rows.getD (base+61) []).getD 4 0∈[8,9,10] := by
    simpa only [value] using small
  exact caps_phase56_six_sixteen_twelve_small61_excluded
    width rows hc base hb h56 h16 h12 actualSmall

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal56SixSixteenTwelveFourClosed.ActualProfile width rows base
  q60 : (rows.getD (base+60) []).take 4=[11,14,10,7]
  seventh55 : (rows.getD (base+55) []).getD 6 0∈[3,7,8]
  not_small61 : (rows.getD (base+61) []).getD 4 0∉[8,9,10]

theorem caps_phase56_six_sixteen_twelve_three_sevenths_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    ActualProfile width rows base := by
  have prior :=
    Terminal56SixSixteenTwelveFourClosed.caps_phase56_six_sixteen_twelve_four_removed_profile
      width rows hc base hb h56 h16 h12
  have notSmall : (rows.getD (base+55) []).getD 6 0∉[0,5] := by
    intro hSmall
    exact caps_phase56_six_sixteen_twelve_zero_five_excluded
      width rows hc base hb h56 h16 h12 hSmall
  have values : (rows.getD (base+55) []).getD 6 0∈[3,7,8] := by
    have old := prior.seventh55
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at old notSmall ⊢
    omega
  exact {
    prior := prior
    q60 := caps_phase56_six_sixteen_twelve_q60 width rows hc base hb h56 h16 h12
    seventh55 := values
    not_small61 := fun hSmall =>
      caps_phase56_six_sixteen_twelve_small61_excluded
        width rows hc base hb h56 h16 h12 hSmall }

#print axioms caps_phase56_six_sixteen_twelve_q60
#print axioms caps_phase56_six_sixteen_twelve_small61_excluded
#print axioms caps_phase56_six_sixteen_twelve_zero_five_excluded
#print axioms caps_phase56_six_sixteen_twelve_three_sevenths_profile
end W20ScalarT240.Terminal56SixSixteenTwelveSmall61
