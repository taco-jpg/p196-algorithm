import P196.W20ScalarT240.Terminal56SixSixteenTwelveTenSixtyFiveAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveTenForwardActual
import P196.W20ScalarT240.Terminal65ThirteenEightFourteenFifthActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveTenSixtyFive
open ColumnNormalization Terminal61EightHighFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (b : Fin 2) : Prop where
  prior : Terminal56SixSixteenTwelveTenForward.ForwardProfile width rows base
  high61 : ∃ w x : Fin 19, ∃ a b c d k : Fin 2,
    Terminal61EightHighFifth.ActualProfile width rows base w x a b c d k
  later65 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal65ThirteenEightFourteenFifth.ActualProfile rows base w A B C D
  width_eight : 8≤width
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5
  q61 : (rows.getD (base+61) []).take 5=[7,6,8,16,9]
  q62 : (rows.getD (base+62) []).take 5=[15,12,17,13,0]
  q63 : (rows.getD (base+63) []).take 5=[7,9,11,12,4]
  q64 : (rows.getD (base+64) []).take 5=[15,9,3,5,9]
  q65 : (rows.getD (base+65) []).take 4=[5,13,8,14]
  cut61_five : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5=1
  cut63_five : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0
  cut64_five : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=0
  cut65_four : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=1
  fifth65 : (rows.getD (base+65) []).getD 4 0∈[16,17,18]

/-- Conditional original12/source53sixth10 attachment. The actual62cut5
witness is retained independently of the selected actual63/64/65 carries. -/
theorem caps_phase56_six_sixteen_twelve_ten_sixty_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hTen : (rows.getD (base+53) []).getD 5 0=10) :
    ∃ b : Fin 2, ActualProfile width rows base b := by
  have p := Terminal56SixSixteenTwelveTenForward.caps_phase56_six_sixteen_twelve_ten_forward_profile
    width rows hc base hb h56 h16 h12 hTen
  obtain ⟨i,C54,incoming⟩ := p.incoming
  obtain ⟨z,A55,B56,C57,D58,E59,F60,K61,future⟩ := incoming.prior.future
  obtain ⟨w,x,B62,C63,D64,K65,high⟩ := future.high61
  have wv : w.val=16 := high.wval.trans
    (take_value (rows.getD (base+61) []) [7,6,8,16,9] 5 3 (by decide) p.q61)
  have xv : x.val=9 := high.xval.trans
    (take_value (rows.getD (base+61) []) [7,6,8,16,9] 5 4 (by decide) p.q61)
  have hw : w=(16 : Fin 19) := Fin.ext wv
  have hx : x=(9 : Fin 19) := Fin.ext xv
  have hA : K61=(1 : Fin 2) := Fin.ext (high.acut.trans p.cut61_five)
  have q62 := high.q62
  rw [hw,hx,hA,row62_nine] at q62
  have q63 := high.q63
  rw [hw,hx,hA,row63_nine] at q63
  have q64raw := high.q64
  rw [hw,hx,hA,row64_nine] at q64raw
  have q65raw := high.q65
  rw [hw,hx,hA,row65_nine] at q65raw
  have value65third := take_value _ _ 4 2 (by decide) q65raw
  change (rows.getD (base+65) []).getD 2 0=8 at value65third
  have value65fourth := take_value _ _ 4 3 (by decide) q65raw
  change (rows.getD (base+65) []).getD 3 0=
    (9+C63.val)%10+5+(9+C63.val+D64.val)/10 at value65fourth
  have port : Terminal65ThirteenFourthPorts.Port 8
      ((9+C63.val)%10+5+(9+C63.val+D64.val)/10) K65.val := by
    simpa only [value65third,value65fourth,high.kcut] using high.later65.port
  obtain ⟨Czero,Dzero,Kone⟩ := fourth_ports C63 D64 K65 port
  have q64 : (rows.getD (base+64) []).take 5=[15,9,3,5,9] := by
    simpa only [Czero] using q64raw
  have q65 : (rows.getD (base+65) []).take 4=[5,13,8,14] := by
    simpa only [Czero,Dzero] using q65raw
  obtain ⟨v,A65,B66,C67,D68,later⟩ :=
    Terminal65ThirteenEightFourteenFifth.caps_phase65_thirteen_eight_fourteen_fifth_profile
      width rows hc base hb q65
  have fifth65 : (rows.getD (base+65) []).getD 4 0∈[16,17,18] := by
    simpa only [later.wval] using later.selected
  exact ⟨B62,{
    prior := p
    high61 := ⟨w,x,K61,B62,C63,D64,K65,high⟩
    later65 := ⟨v,A65,B66,C67,D68,later⟩
    width_eight := incoming.prior.width_eight
    bcut := high.bcut
    q61 := p.q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    cut61_five := p.cut61_five
    cut63_five := high.ccut.symm.trans Czero
    cut64_five := high.dcut.symm.trans Dzero
    cut65_four := high.kcut.symm.trans Kone
    fifth65 := fifth65 }⟩

theorem caps_phase56_six_sixteen_twelve_ten_sixty_five_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hTen : (rows.getD (base+53) []).getD 5 0=10) :
    (rows.getD (base+65) []).take 4=[5,13,8,14] ∧
      highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=1 ∧
      highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5=0 ∧
      highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5=0 ∧
      (rows.getD (base+65) []).getD 4 0∈[16,17,18] := by
  obtain ⟨b,p⟩ := caps_phase56_six_sixteen_twelve_ten_sixty_five_profile
    width rows hc base hb h56 h16 h12 hTen
  exact ⟨p.q65,p.cut65_four,p.cut63_five,p.cut64_five,p.fifth65⟩

#print axioms caps_phase56_six_sixteen_twelve_ten_sixty_five_profile
#print axioms caps_phase56_six_sixteen_twelve_ten_sixty_five_ports
end W20ScalarT240.Terminal56SixSixteenTwelveTenSixtyFive
