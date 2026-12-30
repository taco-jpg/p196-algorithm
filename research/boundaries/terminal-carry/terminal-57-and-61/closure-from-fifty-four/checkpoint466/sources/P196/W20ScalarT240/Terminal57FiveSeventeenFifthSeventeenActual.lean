import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenSixthNineActual
import P196.W20ScalarT240.Terminal55SevenEighthActual
import P196.W20ScalarT240.Terminal61EightFourthActual

namespace W20ScalarT240.Terminal57FiveSeventeenFifthSeventeen
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by
  omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma : Fin 2) : Prop where
  prior : Terminal57FiveSeventeenSixthNine.ActualProfile width rows base m y v z u r s k
    A B a b e alpha beta gamma
  fifth17 : (rows.getD (base+57) []).getD 4 0=17
  u_nine : u.val=9
  b_one : b.val=1
  e_zero : e.val=0
  middle : ∃ w x t : Fin 19, ∃ f g h : Fin 2,
    Terminal57FiveHighMiddle.ActualProfile rows base w x t e f g h
  q59 : (rows.getD (base+59) []).take 5=[15,16,11,8,12]
  cut59_one : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1
  q61 : (rows.getD (base+61) []).take 4=[7,8,12,14]
  later61 : ∃ w : Fin 19, ∃ a61 b62 c63 d64 : Fin 2,
    Terminal61EightFourth.ActualProfile rows base 12 w a61 b62 c63 d64
  cut61_one : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=1
  second65 : (rows.getD (base+65) []).getD 1 0=17
  third65 : (rows.getD (base+65) []).getD 2 0=
    11+highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4

theorem caps_phase57_five_seventeen_fifth_seventeen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hfifth : (rows.getD (base+57) []).getD 4 0=17) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma : Fin 2,
      ActualProfile width rows base m y v z u r s k A B a b e alpha beta gamma := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    Terminal57FiveSeventeenSixthNine.caps_phase57_five_seventeen_sixth_nine_profile
      width rows hc base hb hfive hseventeen
  have incoming : Terminal57FiveSeventeenIncoming.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma := p.prior.prior
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    incoming.prior.prior.prior
  have six : Terminal55SevenSixth.ActualProfile rows base m y v z u A B a b e :=
    seven.prior.prior
  have range : u.val=9 ∨ (11≤u.val ∧ u.val≤18) := by
    simpa only [six.uval] using incoming.sixth56
  have fifthValue : (rows.getD (base+57) []).getD 4 0=
      Terminal55SevenSixth.fifth57 7 u.val b.val := by
    simpa only [incoming.v_seven] using six.fifth_val
  obtain ⟨u9,b1⟩ := fifth_seventeen_source u.val b.val (Nat.le_of_lt_succ b.isLt)
    range (fifthValue.symm.trans hfifth)
  have e0 : e.val=0 := by
    rcases actual_bit_cases e.val (Nat.le_of_lt_succ e.isLt) with zero | one
    · exact zero
    · have source : (s.val+beta.val)/10=1 := seven.cut56_link.trans b1
      have image : k.val=s.val%10 := by
        simpa only [u9,b1] using seven.k_same_cut
      have target : (k.val+gamma.val)/10=1 := seven.cut57_link.trans one
      obtain ⟨s9,beta1,gamma1⟩ := high_cut_equal_one s.val beta.val k.val gamma.val
        (Nat.le_of_lt_succ s.isLt) (Nat.le_of_lt_succ beta.isLt)
        (Nat.le_of_lt_succ gamma.isLt) source image target
      have later := Terminal55SevenEighth.caps_phase57_five_incoming_nine_equal_one
        width rows hc base hb hfive (Or.inr hseventeen)
        (seven.sval.symm.trans s9) (seven.beta_cut.symm.trans beta1)
        (seven.gamma_cut.symm.trans gamma1)
      have lower : 10≤u.val := by simpa only [six.uval] using later.1
      have impossible : (10:Nat)≤9 := by simpa only [u9] using lower
      exact False.elim ((by decide : ¬ ((10:Nat)≤9)) impossible)
  obtain ⟨w,x,t,f,g,h,middle⟩ := six.forward
  have w17 : w.val=17 := middle.wval.trans hseventeen
  have x17 : x.val=17 := middle.xval.trans hfifth
  have row59 : Terminal57FiveHighFifth.row59 w.val x e f=[15,16,11,8,12] := by
    simpa only [w17] using row59_seventeen_zero x e f x17 e0
  have q59 : (rows.getD (base+59) []).take 5=[15,16,11,8,12] :=
    middle.q59raw.trans row59
  have t12 : t.val=12 :=
    congrArg (fun q : List Nat => q.getD 4 0) (middle.q59.symm.trans q59)
  have selected : Terminal57FiveHighMiddle.Selection 12 g.val
      ((rows.getD (base+61) []).getD 2 0) ((rows.getD (base+61) []).getD 3 0) := by
    simpa only [t12] using middle.selection
  obtain ⟨g1,third61,fourth61⟩ := middle_twelve _ _ _ selected
  have q61 : (rows.getD (base+61) []).take 4=[7,8,12,14] :=
    middle.q61.trans (row61_twelve_one t g h t12 g1)
  have entry61 : (rows.getD (base+61) []).take 3=[7,8,12] := by
    have cropped := congrArg (fun q : List Nat => q.take 3) q61
    simpa only [List.take_take] using cropped
  obtain ⟨w61,a61,b62,c63,d64,later61⟩ :=
    Terminal61EightFourth.caps_phase61_eight_fourth_profile
      width rows hc base hb 12 (Or.inr rfl) entry61
  have w14 : w61.val=14 := later61.wval.trans fourth61
  have selected61 : Terminal61EightFourth.Selection 12 14 a61.val c63.val d64.val
      ((rows.getD (base+65) []).getD 2 0) := by
    simpa only [w14] using later61.selection
  obtain ⟨a1,third65⟩ := fourteen_selection _ _ _ _ selected61
  have entry65 : Terminal61EightFourth.SourceEntry 12 ((14+1)/10)
      ((rows.getD (base+65) []).getD 1 0) := by
    simpa only [w14,a1] using later61.entry
  have second65 := fourteen_second _ entry65
  have actualThird65 : (rows.getD (base+65) []).getD 2 0=
      11+highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4 := by
    simpa only [later61.ccut] using third65
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,{
    prior := p
    fifth17 := hfifth
    u_nine := u9
    b_one := b1
    e_zero := e0
    middle := ⟨w,x,t,f,g,h,middle⟩
    q59 := q59
    cut59_one := middle.ccut.symm.trans g1
    q61 := q61
    later61 := ⟨w61,a61,b62,c63,d64,later61⟩
    cut61_one := later61.acut.symm.trans a1
    second65 := second65
    third65 := actualThird65 }⟩

theorem caps_phase57_five_seventeen_fifth_seventeen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hfifth : (rows.getD (base+57) []).getD 4 0=17) :
    (rows.getD (base+56) []).getD 5 0=9 ∧
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=1 ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0 ∧
    (rows.getD (base+59) []).take 5=[15,16,11,8,12] ∧
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 ∧
    (rows.getD (base+61) []).take 4=[7,8,12,14] ∧
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=1 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_profile
      width rows hc base hb hfive hseventeen hfifth
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    p.prior.prior.prior.prior.prior.prior
  have six : Terminal55SevenSixth.ActualProfile rows base m y v z u A B a b e :=
    seven.prior.prior
  exact ⟨six.uval.symm.trans p.u_nine,six.bcut.symm.trans p.b_one,
    six.ecut.symm.trans p.e_zero,p.q59,p.cut59_one,p.q61,p.cut61_one⟩

theorem caps_phase57_five_seventeen_fifth_seventeen_future65
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hfifth : (rows.getD (base+57) []).getD 4 0=17) :
    (rows.getD (base+65) []).getD 1 0=17 ∧
    (rows.getD (base+65) []).getD 2 0=
      11+highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_profile
      width rows hc base hb hfive hseventeen hfifth
  exact ⟨p.second65,p.third65⟩

#print axioms caps_phase57_five_seventeen_fifth_seventeen_profile
#print axioms caps_phase57_five_seventeen_fifth_seventeen_ports
#print axioms caps_phase57_five_seventeen_fifth_seventeen_future65
end W20ScalarT240.Terminal57FiveSeventeenFifthSeventeen
