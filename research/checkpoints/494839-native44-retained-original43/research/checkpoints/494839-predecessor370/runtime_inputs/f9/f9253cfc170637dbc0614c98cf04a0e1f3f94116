import P196.W20ScalarT240.Terminal55SevenForwardJoinAlgebra
import P196.W20ScalarT240.Terminal55SevenSeventhActual
import P196.W20ScalarT240.Terminal57FiveHighSixthForwardActual

namespace W20ScalarT240.Terminal55SevenForwardJoin
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma : Fin 2) : Prop where
  prior : Terminal55SevenSeventh.ActualProfile width rows base m y v z u r s k
    A B a b e alpha beta gamma
  forward : ∃ w x t : Fin 19, ∃ f g h : Fin 2,
    Terminal57FiveHighSixthForward.ActualProfile rows base w x t f g h
  vval : v.val=(rows.getD (base+56) []).getD 4 0
  uval : u.val=(rows.getD (base+56) []).getD 5 0
  sval : s.val=(rows.getD (base+56) []).getD 6 0
  vvalues : v.val=3 ∨ v.val=7
  selected : Joint v.val u.val s.val

theorem caps_phase57_five_high_incoming_pair_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma : Fin 2,
      ActualProfile width rows base m y v z u r s k A B a b e alpha beta gamma := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    Terminal55SevenSeventh.caps_phase57_five_incoming_seventh_profile
      width rows hc base hb hfive hhigh
  obtain ⟨w,x,t,f,g,h,F⟩ :=
    Terminal57FiveHighSixthForward.caps_phase57_five_high_sixth_forward_profile
      width rows hc base hb hfive hhigh
  have forwardProfile : ∃ w x t : Fin 19, ∃ f g h : Fin 2,
      Terminal57FiveHighSixthForward.ActualProfile rows base w x t f g h :=
    ⟨w,x,t,f,g,h,F⟩
  have hv : v.val=3 ∨ v.val=7 := by
    rcases p.prior.prior.seed.2 with ⟨_,h3⟩ | ⟨_,h7⟩
    · exact Or.inl h3
    · exact Or.inr h7
  have incoming : Terminal55SevenSixth.IncomingBounds v.val u.val
      ((k57 u.val s.val beta.val+gamma.val)/10) := by
    unfold k57
    rw [←p.k_eq,p.cut57_link]
    exact p.prior.prior.bounds
  have actualForward : Terminal57FiveHighSixthForward.Allowed
      ((rows.getD (base+57) []).getD 3 0) ((rows.getD (base+57) []).getD 4 0)
      ((rows.getD (base+57) []).getD 5 0) := by
    simpa only [F.wval,F.xval,F.yval] using F.selected
  have forward : Terminal57FiveHighSixthForward.Allowed (10+v.val)
      (x57 v.val u.val s.val beta.val) (k57 u.val s.val beta.val) := by
    rw [p.prior.prior.fourth_val,p.prior.prior.fifth_val,←p.kval] at actualForward
    unfold x57 k57
    rw [p.cut56_link,←p.k_eq]
    exact actualForward
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,{
    prior := p
    forward := forwardProfile
    vval := p.prior.prior.prior.previous.vval
    uval := p.prior.prior.uval
    sval := p.sval
    vvalues := hv
    selected := certificate v.val u s beta gamma hv incoming forward }⟩

#print axioms caps_phase57_five_high_incoming_pair_profile

theorem caps_phase57_five_high_incoming_pair_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    Joint ((rows.getD (base+56) []).getD 4 0) ((rows.getD (base+56) []).getD 5 0)
      ((rows.getD (base+56) []).getD 6 0) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    caps_phase57_five_high_incoming_pair_profile width rows hc base hb hfive hhigh
  simpa only [p.vval,p.uval,p.sval] using p.selected

#print axioms caps_phase57_five_high_incoming_pair_values

theorem caps_phase57_five_high_incoming_nine_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hnine : (rows.getD (base+56) []).getD 6 0=9) :
    Nine ((rows.getD (base+56) []).getD 4 0) ((rows.getD (base+56) []).getD 5 0) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    caps_phase57_five_high_incoming_pair_profile width rows hc base hb hfive hhigh
  have hs : s.val=9 := p.sval.trans hnine
  have joint : Joint v.val u.val 9 := by simpa only [hs] using p.selected
  have refined := nine_values v.val u p.vvalues joint
  simpa only [p.vval,p.uval] using refined

#print axioms caps_phase57_five_high_incoming_nine_values

theorem caps_phase57_five_high_incoming_thirteen_boundary
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hthree : (rows.getD (base+56) []).getD 4 0=3)
    (hu : (rows.getD (base+56) []).getD 5 0=6 ∨
      (rows.getD (base+56) []).getD 5 0=15) :
    (rows.getD (base+56) []).getD 6 0=3 ∨ (rows.getD (base+56) []).getD 6 0=12 := by
  have joint := caps_phase57_five_high_incoming_pair_values width rows hc base hb hfive hhigh
  rw [hthree] at joint
  exact thirteen_boundary _ _ joint hu

#print axioms caps_phase57_five_high_incoming_thirteen_boundary
end W20ScalarT240.Terminal55SevenForwardJoin
