import P196.W20ScalarT240.Terminal57SixteenFutureFifthActual
import P196.W20ScalarT240.Terminal55SevenEighthActual

namespace W20ScalarT240.Terminal57SixteenOriginalFuture
open ExceptionalPrefix ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem caps_original_seed
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hv : (rows.getD (base+56) []).getD 4 0=7)
    (hu : (rows.getD (base+56) []).getD 5 0=16)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (hbeta : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=1)
    (hgamma : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1) :
    (rows.getD (base+57) []).take 7=Terminal57SixteenFutureFifth.seed 4 ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=1 := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,aa,beta,gamma,delta,epsilon,zeta,p⟩ :=
    Terminal55SevenEighth.caps_phase57_five_incoming_eighth_profile
      width rows hc base hb hfive hhigh
  let old := p.prior.prior.prior
  have vval : v.val=7 := old.prior.prior.prior.previous.vval.trans hv
  have uval : u.val=16 := old.prior.prior.uval.trans hu
  have sval : s.val=9 := old.sval.trans hs
  have betaval : beta.val=1 := old.beta_cut.trans hbeta
  have gammaval : gamma.val=1 := old.gamma_cut.trans hgamma
  have corner := p.equal_one sval betaval gammaval
  have bval : b.val=1 := by
    have link := old.cut56_link
    rw [sval,betaval] at link
    omega
  have kval : k.val=7 := by
    simpa only [uval,sval,betaval] using old.k_eq
  have source : (rows.getD (base+57) []).take 7=Terminal57SixteenFutureFifth.seed 4 := by
    have q := p.q57
    rw [vval,uval,bval,kval,corner.2.2.1] at q
    exact q
  exact ⟨source,p.zeta_cut.symm.trans corner.2.2.2⟩

theorem caps_original_fourth_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hv : (rows.getD (base+56) []).getD 4 0=7)
    (hu : (rows.getD (base+56) []).getD 5 0=16)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (hbeta : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=1)
    (hgamma : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1) :
    (rows.getD (base+65) []).take 4=[5,13,8,10] ∧
    highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4=0 := by
  have source := caps_original_seed width rows hc base hb hfive hhigh hv hu hs hbeta hgamma
  exact Terminal57SixteenFutureFifth.caps_seed_fourth_ten width rows hc base hb source.1 source.2

#print axioms caps_original_seed
#print axioms caps_original_fourth_ten
end W20ScalarT240.Terminal57SixteenOriginalFuture
