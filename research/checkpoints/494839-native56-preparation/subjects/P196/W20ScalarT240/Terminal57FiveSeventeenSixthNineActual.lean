import P196.W20ScalarT240.Terminal57FiveSeventeenSixthNineAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenSeventhActual

namespace W20ScalarT240.Terminal57FiveSeventeenSixthNine
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma : Fin 2) : Prop where
  prior : Terminal57FiveSeventeenSeventh.ActualProfile width rows base m y v z u r s k
    A B a b e alpha beta gamma
  allowed : Terminal57FiveHighSixthForward.Allowed 17
    (Terminal55SevenSixth.fifth57 7 u.val b.val) k.val
  nine : u.val=9 →
    b.val=1 ∧ (rows.getD (base+57) []).getD 4 0=17
  sixteen : (rows.getD (base+57) []).getD 4 0=16 →
    u.val=18 ∧ z.val=8 ∧ a.val=1 ∧ 9≤r.val ∧ r.val≤13

theorem caps_phase57_five_seventeen_sixth_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma : Fin 2,
      ActualProfile width rows base m y v z u r s k A B a b e alpha beta gamma := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    Terminal57FiveSeventeenSeventh.caps_phase57_five_seventeen_seventh_profile
      width rows hc base hb hfive hseventeen
  have incoming : Terminal57FiveSeventeenIncoming.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma := p.prior
  have forward : Terminal55SevenForwardJoin.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma := incoming.prior.prior
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma := forward.prior
  have six : Terminal55SevenSixth.ActualProfile rows base m y v z u A B a b e :=
    seven.prior.prior
  obtain ⟨w,x,t,f,g,h,later⟩ := forward.forward
  have same_w : w.val=17 := later.wval.trans hseventeen
  have fifthValue : (rows.getD (base+57) []).getD 4 0=
      Terminal55SevenSixth.fifth57 7 u.val b.val := by
    simpa only [incoming.v_seven] using six.fifth_val
  have same_x : x.val=Terminal55SevenSixth.fifth57 7 u.val b.val :=
    later.xval.trans fifthValue
  have same_t : t.val=k.val := later.yval.trans seven.kval.symm
  have allowed : Terminal57FiveHighSixthForward.Allowed 17
      (Terminal55SevenSixth.fifth57 7 u.val b.val) k.val := by
    simpa only [same_w,same_x,same_t] using later.selected
  have zLower : 5≤z.val := by simpa only [six.zval] using incoming.sixth55.1
  have zUpper : z.val≤9 := by simpa only [six.zval] using incoming.sixth55.2
  have old5 : (z.val+a.val)/10=0 := six.cut55_link.trans incoming.A_zero
  have adjacent : z.val≤r.val+6 ∧ r.val≤z.val+5 := by
    simpa only [six.zval,seven.rval] using p.adjacent55
  have nine : u.val=9 →
      b.val=1 ∧ (rows.getD (base+57) []).getD 4 0=17 := by
    intro u9
    by_cases tight : z.val≤r.val+5
    · obtain ⟨b1,value⟩ := nine_carry z.val a.val r.val alpha.val u.val s.val beta.val b.val k.val
        zLower zUpper (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ alpha.isLt)
        (Nat.le_of_lt_succ beta.isLt) (Nat.le_of_lt_succ b.isLt)
        old5 six.u_eq tight seven.cut55_link seven.s_eq seven.cut56_link
        seven.k_same_cut allowed u9
      exact ⟨b1,fifthValue.trans value⟩
    · have equality : z.val=r.val+6 := by omega
      obtain ⟨zNine,aZero⟩ := nine_source z.val a.val zLower zUpper
        (Nat.le_of_lt_succ a.isLt) old5 (six.u_eq.symm.trans u9)
      have rThree : r.val=3 := by omega
      have alphaOne := p.lower_boundary equality
      have sEight : s.val=8 := by
        simpa only [zNine,rThree,alphaOne,Terminal55SevenSeventh.seventh56] using seven.s_eq
      have joint : Terminal55SevenForwardJoin.Joint 7 9 8 := by
        simpa only [incoming.v_seven,u9,sEight] using forward.selected
      exact False.elim (Terminal57FiveSeventeenSeventh.nine_eight_join_excluded joint)
  have sixteen : (rows.getD (base+57) []).getD 4 0=16 →
      u.val=18 ∧ z.val=8 ∧ a.val=1 ∧ 9≤r.val ∧ r.val≤13 := by
    intro value
    have range : u.val=9 ∨ (11≤u.val ∧ u.val≤18) := by
      simpa only [six.uval] using incoming.sixth56
    have u18 := sixteen_requires_eighteen u.val b.val (Nat.le_of_lt_succ b.isLt)
      range (fun u9 => (nine u9).1) (fifthValue.symm.trans value)
    obtain ⟨z8,a1⟩ := eighteen_source z.val a.val zLower zUpper
      (Nat.le_of_lt_succ a.isLt) old5 (six.u_eq.symm.trans u18)
    have cut : (r.val+alpha.val)/10=1 := by
      simpa only [a1] using seven.cut55_link
    have upper : r.val≤8+5 := by simpa only [z8] using adjacent.2
    have lower : 9≤r.val := by
      have bound := Nat.le_of_lt_succ alpha.isLt
      omega
    exact ⟨u18,z8,a1,lower,upper⟩
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,{
    prior := p
    allowed := allowed
    nine := nine
    sixteen := sixteen }⟩

theorem caps_phase57_five_seventeen_sixth_nine_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hnine : (rows.getD (base+56) []).getD 5 0=9) :
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=1 ∧
      (rows.getD (base+57) []).getD 4 0=17 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    caps_phase57_five_seventeen_sixth_nine_profile width rows hc base hb hfive hseventeen
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    p.prior.prior.prior.prior.prior
  have six : Terminal55SevenSixth.ActualProfile rows base m y v z u A B a b e :=
    seven.prior.prior
  have selected := p.nine (six.uval.trans hnine)
  exact ⟨six.bcut.symm.trans selected.1,selected.2⟩

theorem caps_phase57_five_seventeen_fifth_sixteen_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hseventeen : (rows.getD (base+57) []).getD 3 0=17)
    (hsixteen : (rows.getD (base+57) []).getD 4 0=16) :
    (rows.getD (base+56) []).getD 5 0=18 ∧
    (rows.getD (base+55) []).getD 5 0=8 ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=1 ∧
    9≤(rows.getD (base+55) []).getD 6 0 ∧
      (rows.getD (base+55) []).getD 6 0≤13 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    caps_phase57_five_seventeen_sixth_nine_profile width rows hc base hb hfive hseventeen
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    p.prior.prior.prior.prior.prior
  have six : Terminal55SevenSixth.ActualProfile rows base m y v z u A B a b e :=
    seven.prior.prior
  obtain ⟨u18,z8,a1,rLower,rUpper⟩ := p.sixteen hsixteen
  exact ⟨six.uval.symm.trans u18,six.zval.symm.trans z8,six.acut.symm.trans a1,
    by simpa only [seven.rval] using rLower,
    by simpa only [seven.rval] using rUpper⟩

#print axioms caps_phase57_five_seventeen_sixth_nine_profile
#print axioms caps_phase57_five_seventeen_sixth_nine_ports
#print axioms caps_phase57_five_seventeen_fifth_sixteen_ports
end W20ScalarT240.Terminal57FiveSeventeenSixthNine
