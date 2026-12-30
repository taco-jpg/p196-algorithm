import P196.W20ScalarT240.Terminal13HighForcedFuture

namespace W20ScalarT240.Terminal13HighEarlySixth
open ColumnNormalization Terminal13TwelveSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem zero_one_contra (n : Nat) (hz : n=0) (ho : n=1) : False := by
  omega

private theorem bit_one_of_ne_zero (a : Nat) (ha : a≤1) (hz : a≠0) : a=1 := by
  omega

private theorem quotient_one_lower (y e : Nat) (he : e≤1)
    (hq : 1=(y+e)/10) : 9≤y := by
  omega

theorem caps_low11_high13_sixth_ne_eleven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    (rows.getD (base+13) []).getD 5 0≠11 := by
  intro eleven
  have zero := caps_high13_small_source_late_zero
    width rows hc base hb k11 hentry h13one (Or.inl eleven)
  have one := Terminal13HighForcedFuture.caps_low11_high13_cut17_one
    width rows hc base hb k11 hentry h13one
  exact zero_one_contra _ zero.2 one

theorem caps_low11_high13_sixteen_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (sixteen : (rows.getD (base+13) []).getD 5 0=16) :
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1 := by
  obtain ⟨x,y,a,b,c,d,e,f,p⟩ :=
    caps_high13_sixth_seventh_profile width rows hc base hb k11 hentry h13one
  have one := Terminal13HighForcedFuture.caps_low11_high13_cut17_one
    width rows hc base hb k11 hentry h13one
  have nz : a.val≠0 := by
    intro azero
    have cutzero : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=0 :=
      p.acut.symm.trans azero
    have zero := caps_high13_small_source_late_zero
      width rows hc base hb k11 hentry h13one (Or.inr ⟨sixteen,cutzero⟩)
    exact zero_one_contra _ zero.2 one
  exact p.acut.symm.trans (bit_one_of_ne_zero a.val (Nat.le_of_lt_succ a.isLt) nz)

theorem caps_low11_high13_sixth_refined_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    let x := (rows.getD (base+13) []).getD 5 0
    x=12 ∨ x=13 ∨ x=14 ∨ x=16 ∨ x=17 ∨ x=18 := by
  have cover := caps_high13_sixth_cover width rows hc base hb k11 hentry h13one
  rcases cover with eleven | rest
  · exact False.elim
      (caps_low11_high13_sixth_ne_eleven width rows hc base hb k11 hentry h13one eleven)
  · exact rest

theorem caps_low11_high13_sixteen_seventh_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (sixteen : (rows.getD (base+13) []).getD 5 0=16) :
    9≤(rows.getD (base+13) []).getD 6 0 := by
  obtain ⟨x,y,a,b,c,d,e,f,p⟩ :=
    caps_high13_sixth_seventh_profile width rows hc base hb k11 hentry h13one
  have actual_one := caps_low11_high13_sixteen_cut_one
    width rows hc base hb k11 hentry h13one sixteen
  have aone : a.val=1 := p.acut.trans actual_one
  have link : 1=(y.val+e.val)/10 := aone.symm.trans p.seventh_link
  have bound := quotient_one_lower y.val e.val (Nat.le_of_lt_succ e.isLt) link
  simpa only [p.yval] using bound

#print axioms caps_low11_high13_sixth_ne_eleven
#print axioms caps_low11_high13_sixteen_cut_one
#print axioms caps_low11_high13_sixth_refined_cover
#print axioms caps_low11_high13_sixteen_seventh_lower
end W20ScalarT240.Terminal13HighEarlySixth
