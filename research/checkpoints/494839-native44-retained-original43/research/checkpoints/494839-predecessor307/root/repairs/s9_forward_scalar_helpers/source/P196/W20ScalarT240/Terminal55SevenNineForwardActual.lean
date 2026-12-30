import P196.W20ScalarT240.Terminal55SevenNineForwardAlgebra
import P196.W20ScalarT240.Terminal55SevenNineActual
import P196.W20ScalarT240.Terminal55SevenForwardJoinActual

namespace W20ScalarT240.Terminal55SevenNineForward
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem nine_cut (s beta b : Nat) (hs : s=9) (hb : beta≤1)
    (hcut : (s+beta)/10=b) : b=beta := by
  omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e aa beta gamma : Fin 2) (j : Fin 3) : Prop where
  prior : Terminal55SevenForwardJoin.ActualProfile width rows base
    m y v z u r s k A B a b e aa beta gamma
  source_r : r.val=seventh55 j
  source_alpha : aa.val=alpha z.val
  source_u : u.val=u56 z.val j
  nine : s.val=9
  selected : Selected v.val u.val beta.val gamma.val

theorem caps_phase57_five_high_incoming_nine_forward_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hnine : (rows.getD (base+56) []).getD 6 0=9) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e aa beta gamma : Fin 2, ∃ j : Fin 3,
      ActualProfile width rows base m y v z u r s k A B a b e aa beta gamma j := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,aa,beta,gamma,J⟩ :=
    Terminal55SevenForwardJoin.caps_phase57_five_high_incoming_pair_profile
      width rows hc base hb hfive hhigh
  let p := J.prior
  have hs : s.val=9 := J.sval.trans hnine
  obtain ⟨j,hr,ha⟩ := source_index z.val r.val aa.val
    (Nat.le_of_lt_succ z.isLt) (Nat.le_of_lt_succ r.isLt)
    (Nat.le_of_lt_succ aa.isLt) (p.s_eq.symm.trans hs)
  have hu : u.val=u56 z.val j := by
    rw [p.prior.prior.u_eq]
    unfold u56
    rw [←hr,←ha,p.cut55_link]
  have hbeta : b.val=beta.val :=
    nine_cut s.val beta.val b.val hs (Nat.le_of_lt_succ beta.isLt) p.cut56_link
  have hk : k.val=k57 z.val j beta.val := by
    unfold k57
    rw [←hu,←hs]
    exact p.k_eq
  have incoming : Terminal55SevenSixth.IncomingBounds v.val (u56 z.val j)
      ((k57 z.val j beta.val+gamma.val)/10) := by
    rw [←hu,←hk,p.cut57_link]
    exact p.prior.prior.bounds
  have ports0 := Terminal55SevenNine.caps_phase57_five_incoming_nine_ports
    width rows hc base hb hfive hhigh hnine
  have ports : Compatible z.val u.val r.val aa.val beta.val gamma.val := by
    apply compatible_of_ports
    simpa only [p.prior.prior.zval,p.prior.prior.uval,p.rval,
      p.alpha_cut,p.beta_cut,p.gamma_cut] using ports0
  rw [hr,ha,hu] at ports
  obtain ⟨w,x,t,f,g,h,F⟩ := J.forward
  have hw : w.val=10+v.val := F.wval.trans p.prior.prior.fourth_val
  have hx : x.val=x57 v.val z.val j beta.val := by
    rw [F.xval,p.prior.prior.fifth_val,hbeta,hu]
    rfl
  have ht : t.val=k57 z.val j beta.val := (F.yval.trans p.kval.symm).trans hk
  have hf : f=gamma := Fin.ext (F.acut.trans p.gamma_cut.symm)
  have row_eq : Terminal57FiveHighSixthForward.row59 w.val x t f g=
      row59 v.val z j beta gamma g := by
    unfold Terminal57FiveHighSixthForward.row59 Terminal57FiveHighSixthForward.row58
      row59 row58
    rw [hw,hx,ht,hf]
  have pair := F.pair
  have future := F.future
  rw [row_eq] at pair future
  have chosen := certificate v.val z j beta gamma g h J.vvalues incoming ports pair future
  have selected : Selected v.val u.val beta.val gamma.val := by
    simpa only [←hu] using chosen
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,aa,beta,gamma,j,{
    prior := J
    source_r := hr
    source_alpha := ha
    source_u := hu
    nine := hs
    selected := selected }⟩

#print axioms caps_phase57_five_high_incoming_nine_forward_profile

theorem caps_phase57_five_high_incoming_nine_forward_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hnine : (rows.getD (base+56) []).getD 6 0=9) :
    Selected ((rows.getD (base+56) []).getD 4 0) ((rows.getD (base+56) []).getD 5 0)
      (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,aa,beta,gamma,j,p⟩ :=
    caps_phase57_five_high_incoming_nine_forward_profile width rows hc base hb hfive hhigh hnine
  simpa only [p.prior.vval,p.prior.uval,p.prior.prior.beta_cut,p.prior.prior.gamma_cut]
    using p.selected

#print axioms caps_phase57_five_high_incoming_nine_forward_values

theorem caps_phase57_five_high_incoming_seven_nine_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hv : (rows.getD (base+56) []).getD 4 0=7)
    (hu : (rows.getD (base+56) []).getD 5 0=9)
    (hs : (rows.getD (base+56) []).getD 6 0=9) : False := by
  have result := caps_phase57_five_high_incoming_nine_forward_values
    width rows hc base hb hfive hhigh hs
  rw [hv,hu] at result
  exact seventeen_nine_excluded _ _ result

#print axioms caps_phase57_five_high_incoming_seven_nine_nine_excluded

theorem caps_phase57_five_high_incoming_three_three_nine_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hv : (rows.getD (base+56) []).getD 4 0=3)
    (hu : (rows.getD (base+56) []).getD 5 0=3)
    (hs : (rows.getD (base+56) []).getD 6 0=9) :
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=0 ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0 := by
  have result := caps_phase57_five_high_incoming_nine_forward_values
    width rows hc base hb hfive hhigh hs
  rw [hv,hu] at result
  exact three_three_ports _ _ result

#print axioms caps_phase57_five_high_incoming_three_three_nine_ports
end W20ScalarT240.Terminal55SevenNineForward
