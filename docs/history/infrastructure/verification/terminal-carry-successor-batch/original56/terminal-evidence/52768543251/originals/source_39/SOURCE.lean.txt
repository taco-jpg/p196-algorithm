import P196.W20ScalarT240.Terminal61EightTwelveFourteenFifthActual
import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenActual

namespace W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenForward
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma : Fin 2) : Prop where
  prior : Terminal57FiveSeventeenFifthSeventeen.ActualProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma
  q60 : (rows.getD (base+60) []).take 5=[11,14,3,18,5]
  fifth61_upper : (rows.getD (base+61) []).getD 4 0≤15
  forward : ∃ x : Fin 16, ∃ a61 b62 c63 d64 : Fin 2,
    Terminal61EightTwelveFourteenFifth.ActualProfile rows base x a61 b62 c63 d64

theorem caps_phase57_five_seventeen_fifth_seventeen_forward_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hfifth : (rows.getD (base+57) []).getD 4 0=17) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma : Fin 2,
      ActualProfile width rows base m y v z u r s k A B a b e alpha beta gamma := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    Terminal57FiveSeventeenFifthSeventeen.caps_phase57_five_seventeen_fifth_seventeen_profile
      width rows hc base hb hfive hseventeen hfifth
  have oldWidth : Terminal57FiveHighWidthEight.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    p.prior.prior.prior.prior
  have hw : 6≤width := Nat.le_trans (by decide : 6≤8) oldWidth.width_eight
  obtain ⟨w,x,t,f,g,h,middle⟩ := p.middle
  have t12 : t.val=12 :=
    congrArg (fun q : List Nat => q.getD 4 0) (middle.q59.symm.trans p.q59)
  have g1 : g.val=1 := middle.ccut.trans p.cut59_one
  have q60 : (rows.getD (base+60) []).take 5=[11,14,3,18,5] :=
    middle.q60.trans (Terminal61EightTwelveFourteenFifth.row60_twelve_one t g t12 g1)
  have upper :=
    Terminal61EightTwelveFourteenFifth.caps_phase60_eleven_fourteen_three_eighteen_five_upper
      width rows hc base hb hw q60
  have forward := Terminal61EightTwelveFourteenFifth.caps_phase61_eight_twelve_fourteen_fifth_profile
    width rows hc base hb p.q61 upper
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,{
    prior := p
    q60 := q60
    fifth61_upper := upper
    forward := forward }⟩

theorem caps_phase57_five_seventeen_fifth_seventeen_forward_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hfifth : (rows.getD (base+57) []).getD 4 0=17) :
    Terminal61EightTwelveFourteenFifth.Selected
      ((rows.getD (base+61) []).getD 4 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5)
      (highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5)
      ((rows.getD (base+65) []).getD 3 0) ∧
    (rows.getD (base+65) []).take 3=[5,17,11] ∧
    (rows.getD (base+69) []).take 3=
      [12,10,(rows.getD (base+69) []).getD 2 0] ∧
    (((rows.getD (base+65) []).getD 3 0,
       highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4,
       (rows.getD (base+69) []).getD 2 0)∈
      [(12,0,1),(12,1,3),(13,0,5),(13,1,7)]) ∧
    highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4=1 ∧
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2=0 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_forward_profile
      width rows hc base hb hfive hseventeen hfifth
  obtain ⟨x,a61,b62,c63,d64,later⟩ := p.forward
  exact ⟨by simpa only [later.xval,later.acut,later.ccut] using later.selected,
    later.prefix65,later.q69,later.ports69,later.cut67four_one,later.cut69two_zero⟩

#print axioms caps_phase57_five_seventeen_fifth_seventeen_forward_profile
#print axioms caps_phase57_five_seventeen_fifth_seventeen_forward_ports
end W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenForward
