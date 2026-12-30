import P196.W20ScalarT240.Terminal56SixSixteenTwelveTenForwardAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSourceActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveTenForward
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196TwelveHelper0
private abbrev phase_lt := p196TwelveHelper1
private abbrev actual_forward := p196TwelveHelper3
private abbrev take_value := p196TwelveHelper4
private abbrev take_succ_getD := p196TwelveHelper5
private abbrev actual_cut := p196TwelveHelper6

private theorem family_exists (j : Fin 3) (h : j.val=0 ∨ j.val=2) :
    ∃ i : Fin 2, family i=j := by
  rcases h with h | h
  · exact ⟨0,Fin.ext h.symm⟩
  · exact ⟨1,Fin.ext h.symm⟩

private theorem ten_choice (x z y a : Nat) (ha : a≤1)
    (selected :
      (x=10 ∧ z=0 ∧ 9≤y ∧ y≤10 ∧ (y=10 → a=0)) ∨
      (x=15 ∧ z=5 ∧ 5≤y ∧ y≤9 ∧ (y=9 → a=0)))
    (hx : x=10) (cut : (y+a)/10=1) :
    ∃ j : Fin 2, y=9+j.val ∧ a=(inlet j).val := by
  rcases selected with ⟨_,_,lo,hi,zero⟩ | ⟨bad,_,_,_,_⟩
  · have casesY : y=9 ∨ y=10 := by omega
    rcases casesY with hy | hy
    · refine ⟨0,by simpa using hy,?_⟩
      change a=1
      omega
    · refine ⟨1,by simpa using hy,?_⟩
      change a=0
      exact zero hy
  · omega

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (i j C : Fin 2) : Prop where
  prior : Terminal56SixSixteenTwelveSource.OriginalProfile width rows base
  q53 : (rows.getD (base+53) []).take 7=initial i j
  q54 : (rows.getD (base+54) []).take 7=row54 i j
  q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,6,1+j.val]
  cut53_seven : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7=(inlet j).val
  Ccut : C.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7
  cut54_six : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6=0

theorem caps_phase56_six_sixteen_twelve_ten_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hTen : (rows.getD (base+53) []).getD 5 0=10) :
    ∃ i j C : Fin 2, IncomingProfile width rows base i j C := by
  have p := Terminal56SixSixteenTwelveSource.caps_phase56_six_sixteen_twelve_source_profile
    width rows hc base hb h56 h16 h12
  obtain ⟨g,x,A0,B0,C0,source,choice⟩ := p.source
  rcases choice with ⟨_,five,_,_⟩ | ⟨outer,s,t,u,v,w,z,r,y,F,D,A,q⟩
  · have hx := source.xval.trans hTen
    omega
  · have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) p.width_eight
    have hx : x.val=10 := source.xval.trans hTen
    have ports53 := edge_ports width (base+53) _ _
      (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
    have index6 : 6<(rows.getD (base+53) []).length := by
      rw [ports53.1]
      exact Nat.lt_of_lt_of_le (by decide : 6<8) p.width_eight
    have cut6one : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1 := by
      rcases q.source_cut with ⟨_,one⟩ | ⟨bad,_⟩
      · exact one
      · omega
    have cut : (y.val+A.val)/10=1 := by
      have eq := highCarryAt_eq (rows.getD (base+53) []) (scalarCarry (base+53)) 6 index6
      rw [←q.yval,←q.Acut] at eq
      exact eq.symm.trans cut6one
    obtain ⟨j,hy,ha⟩ := ten_choice x.val z.val y.val A.val
      (Nat.le_of_lt_succ A.isLt) q.selected hx cut
    obtain ⟨i,hi⟩ := family_exists g outer
    have q53 : (rows.getD (base+53) []).take 7=initial i j := by
      calc
        _=(rows.getD (base+53) []).take 6 ++ [(rows.getD (base+53) []).getD 6 0] :=
          take_succ_getD _ 6 index6
        _=(Terminal56SixSixteenSixthSource.source53 g ++ [x.val]) ++ [y.val] := by
          rw [source.q53,←q.yval]
        _=initial i j := by rw [hx,hy,←hi,List.append_assoc]; rfl
    obtain ⟨A53,A53cut,out53⟩ := actual_forward width rows hc base hb
      53 (by decide) 7 (by decide) hw7 7 (by decide)
    have A53eq : A53=inlet j := Fin.ext (A53cut.trans (q.Acut.symm.trans ha))
    have q54 : (rows.getD (base+54) []).take 7=row54 i j := by
      simpa only [forwardPrefix,q53,A53eq,row54] using out53
    obtain ⟨C,Ccut,out54⟩ := actual_forward width rows hc base hb
      54 (by decide) 7 (by decide) hw7 7 (by decide)
    have q55 : (rows.getD (base+55) []).take 7=row55 i j C := by
      simpa only [forwardPrefix,q54,row55] using out54
    have literal := two_incoming_literals i j C
    have cut54 := actual_cut width rows hc (base+54) (phase_lt base 54 hb (by decide))
      6 hw7 _ q54 C Ccut
    exact ⟨i,j,C,{
      prior := p
      q53 := q53
      q54 := q54
      q55 := q55.trans literal.2
      cut53_seven := q.Acut.symm.trans ha
      Ccut := Ccut
      cut54_six := cut54.trans literal.1 }⟩

structure ForwardProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  incoming : ∃ i C : Fin 2, IncomingProfile width rows base i 1 C
  seventh55 : (rows.getD (base+55) []).getD 6 0=2
  cut55_seven : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=1
  cut57_six : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1
  cut59_six : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6=1
  cut60_six : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6=1
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,9]
  cut61_five : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1

theorem caps_phase56_six_sixteen_twelve_ten_forward_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hTen : (rows.getD (base+53) []).getD 5 0=10) :
    ForwardProfile width rows base := by
  obtain ⟨i,j,C0,p⟩ := caps_phase56_six_sixteen_twelve_ten_incoming_profile
    width rows hc base hb h56 h16 h12 hTen
  obtain ⟨z,a,b,c,d,e,f,k,future⟩ := p.prior.future
  have value55 := take_value _ _ 7 6 (by decide) p.q55
  change (rows.getD (base+55) []).getD 6 0=1+j.val at value55
  have hz : z=smallZ j := Fin.ext (future.zval.trans value55)
  subst z
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) p.prior.width_eight
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤8) p.prior.width_eight
  have cut57 := actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
    5 hw6 _ future.q57 c future.ccut
  have cut59 := actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
    5 hw6 _ future.q59 e future.ecut
  have cut61 := actual_cut width rows hc (base+61) (phase_lt base 61 hb (by decide))
    4 hw5 _ future.q61 k future.kcut
  obtain ⟨cu,cy,ct,cA,cB,cC,cD,cE,cF,cG,cH,carry⟩ := future.carry
  have actualSum := (carry.twelve h12).1
  have sum :
      ((Terminal56SixSixteenTwelveHigh61.row57 (smallZ j) a b).getD 5 0+c.val)/10+
      ((Terminal56SixSixteenTwelveHigh61.row59 (smallZ j) a b c d).getD 5 0+e.val)/10=1 := by
    simpa only [cut57,cut59] using actualSum
  have selected := small_future j a b c d e f k sum
    (cut61.symm.trans future.cut61_four)
  rcases selected with ⟨hj,ha,hc57,he,hf,hk,literal61⟩
  have jone : j=(1 : Fin 2) := Fin.ext hj
  exact {
    incoming := ⟨i,C0,by simpa only [jone] using p⟩
    seventh55 := by simpa only [hj] using value55
    cut55_seven := future.acut.symm.trans ha
    cut57_six := future.ccut.symm.trans hc57
    cut59_six := future.ecut.symm.trans he
    cut60_six := future.fcut.symm.trans hf
    q61 := future.q61.trans literal61
    cut61_five := future.kcut.symm.trans hk }

theorem caps_phase56_six_sixteen_twelve_ten_source_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hTen : (rows.getD (base+53) []).getD 5 0=10) :
    (rows.getD (base+53) []).getD 6 0=10 ∧
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7=0 := by
  have p := caps_phase56_six_sixteen_twelve_ten_forward_profile
    width rows hc base hb h56 h16 h12 hTen
  obtain ⟨i,C,q⟩ := p.incoming
  have value := take_value _ _ 7 6 (by decide) q.q53
  have hi : i.val=0 ∨ i.val=1 := by omega
  have ten : (initial i 1).getD 6 0=10 := by
    rcases hi with hi | hi <;>
      simp [initial,family,hi,Terminal56SixSixteenSixthSource.source53]
  exact ⟨value.trans ten,by simpa [inlet] using q.cut53_seven⟩

#print axioms caps_phase56_six_sixteen_twelve_ten_incoming_profile
#print axioms caps_phase56_six_sixteen_twelve_ten_forward_profile
#print axioms caps_phase56_six_sixteen_twelve_ten_source_seventh
end W20ScalarT240.Terminal56SixSixteenTwelveTenForward
