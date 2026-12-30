import P196.W20ScalarT240.Terminal56SixSixteenTwelveTenSixthActual
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSeventhActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveTwoClosed
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev phase_lt := p196TwelveHelper1
private abbrev actual_cut := p196TwelveHelper6

theorem caps_phase56_six_sixteen_twelve_two_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hTwo : (rows.getD (base+55) []).getD 6 0=2) : False := by
  obtain ⟨z,a,b,c,d,e,f,k,p⟩ :=
    Terminal56SixSixteenTwelveHigh61.caps_phase56_six_sixteen_twelve_high61_profile
      width rows hc base hb h56 h16 h12
  have hz : z=(2 : Fin 19) := Fin.ext (p.zval.trans hTwo)
  subst z
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) p.width_seven
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) p.width_seven
  have cut57 := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
    5 hw6 _ p.q57 c p.ccut
  have cut59 := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
    5 hw6 _ p.q59 e p.ecut
  have cut61 := actual_cut width rows hc (base+61) (phase_lt base 61 hb (by decide))
    4 hw5 _ p.q61 k p.kcut
  obtain ⟨cu,cy,ct,cA,cB,cC,cD,cE,cF,cG,cH,carry⟩ := p.carry
  have sum :
      ((Terminal56SixSixteenTwelveHigh61.row57 2 a b).getD 5 0+c.val)/10+
      ((Terminal56SixSixteenTwelveHigh61.row59 2 a b c d).getD 5 0+e.val)/10=1 := by
    simpa only [cut57,cut59] using (carry.twelve h12).1
  have selected := Terminal56SixSixteenTwelveTenForward.small_future
    1 a b c d e f k sum (cut61.symm.trans p.cut61_four)
  rcases selected with ⟨_,ha,hc57,he,hf,hk,literal61⟩
  have aone : a=(1 : Fin 2) := Fin.ext ha
  have cone : c=(1 : Fin 2) := Fin.ext hc57
  have eone : e=(1 : Fin 2) := Fin.ext he
  have q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,9] :=
    p.q61.trans literal61
  have cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=1 :=
    p.fcut.symm.trans hf
  have one61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1 :=
    p.kcut.symm.trans hk
  have history : ∃ (w x : Fin 19) (A B C D K : Fin 2),
      Terminal61EightHighFifth.ActualProfile width rows base w x A B C D K := by
    obtain ⟨w,x,l,m,n,o,h⟩ := p.high61
    exact ⟨w,x,k,l,m,n,o,h⟩
  have q60 : (rows.getD (base+60) []).take 6=[11,14,10,7,18,9] := by
    calc
      _=Terminal56SixSixteenTwelveHigh61.row60 2 a b c d e := p.q60
      _=Terminal56SixSixteenTwelveHigh61.row60 2 1 b 1 d 1 := by
        rw [aone,cone,eone]
      _=[11,14,10,7,18,9] :=
        Terminal56SixSixteenTwelveTenSixth.row60_ten b d
  exact Terminal56SixSixteenTwelveTenSixth.caps_phase60_sixth_high_nine_excluded
    width rows hc base hb q60 cut60 q61 one61 history

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ (j : Fin 3) (x : Fin 19) (a b c A C : Fin 2) (y t z : Nat),
    Terminal56SixSixteenTwelveSeventh.ActualProfile width rows base j x a b c A C y t z
  seventh55 : (rows.getD (base+55) []).getD 6 0∈[0,3,4,5,7,8]
  not_ten : (rows.getD (base+53) []).getD 5 0≠10

theorem caps_phase56_six_sixteen_twelve_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    ActualProfile width rows base := by
  have notTen : (rows.getD (base+53) []).getD 5 0≠10 := by
    intro hTen
    exact Terminal56SixSixteenTwelveTenSixth.caps_phase56_six_sixteen_twelve_ten_excluded
      width rows hc base hb h56 h16 h12 hTen
  obtain ⟨j,x,a,b,c,A,C,y,t,z,p⟩ :=
    Terminal56SixSixteenTwelveSeventh.caps_phase56_six_sixteen_twelve_remaining_seventh_profile
      width rows hc base hb h56 h16 h12 notTen
  have notTwo : (rows.getD (base+55) []).getD 6 0≠2 := by
    intro hTwo
    exact caps_phase56_six_sixteen_twelve_two_excluded
      width rows hc base hb h56 h16 h12 hTwo
  have values : (rows.getD (base+55) []).getD 6 0∈[0,3,4,5,7,8] := by
    have old := p.dead.seventh55
    simp only [List.mem_cons,List.not_mem_nil,or_false] at old ⊢
    omega
  exact {prior := ⟨j,x,a,b,c,A,C,y,t,z,p⟩, seventh55 := values, not_ten := notTen}

#print axioms caps_phase56_six_sixteen_twelve_two_excluded
#print axioms caps_phase56_six_sixteen_twelve_refined_profile
end W20ScalarT240.Terminal56SixSixteenTwelveTwoClosed
