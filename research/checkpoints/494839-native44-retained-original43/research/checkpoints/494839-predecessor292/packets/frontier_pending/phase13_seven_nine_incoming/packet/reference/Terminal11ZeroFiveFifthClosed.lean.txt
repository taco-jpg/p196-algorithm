import P196.W20ScalarT240.Terminal11ZeroFiveFifthActual
import P196.W20ScalarT240.Terminal11ZeroFiveBadExcluded

namespace W20ScalarT240.Terminal11ZeroFiveFifthClosed
open ExceptionalPrefix Terminal76Boundary ColumnNormalization Terminal11ZeroFiveFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SourceCase (k j y a : Nat) (q12 : List Nat) : Prop :=
  (j=1 ∧ y=11 ∧ a=k ∧ q12=[3,14,1+9*k,5,3]) ∨
  (j=1 ∧ y=15+k ∧ a=1-k ∧ q12=[3,14,1+9*k,5,12]) ∨
  (j=2 ∧ y=1 ∧ a=k ∧ q12=[3,14,1+9*k,14,3]) ∨
  (j=2 ∧ y=5+k ∧ a=1-k ∧ q12=[3,14,1+9*k,14,12])

theorem caps_phase11_zero_five_good_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    ∃ j : Fin 3, ∃ y : Fin 19, ∃ a b c d : Fin 2,
      y.val=(rows.getD (base+11) []).getD 4 0 ∧
      a.val=highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 5 ∧
      b.val=highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 5 ∧
      c.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4 ∧
      d.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 4 ∧
      (rows.getD (base+11) []).take 5=[1,7,5*k.val,10*(1-k.val)+offset j,y.val] ∧
      highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 4=
        (if j.val=1 then 1 else 0) ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3=0 ∧
      SourceCase k.val j.val y.val a.val ((rows.getD (base+12) []).take 5) ∧
      (rows.getD (base+13) []).take 4=[8,6,6,8] ∧
      (rows.getD (base+14) []).take 4=[17,12,12,16+c.val] ∧
      (rows.getD (base+15) []).take 4=[8,11,6,10+c.val] ∧
      highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 3=1 := by
  obtain ⟨j,y,a,b,c,d,yy,aa,ba,ca,da,q11,h11,h13,h14,p⟩ :=
    caps_phase11_zero_five_fifth_profile width rows hc base hb hw k hentry
  have jn := profile_offset_nonzero k.val j.val y.val a.val b.val c.val d.val _ _ _ _ p
  have h13zero : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3=0 := by
    rcases jn with j1 | j2
    · simpa [j1] using h13
    · simpa [j2] using h13
  rcases p with p | p | p | p | p
  · rcases p with ⟨j1,y11,ak,q12,q13,q14,q15,quot⟩
    exact ⟨j,y,a,b,c,d,yy,aa,ba,ca,da,q11,h11,h13zero,
      Or.inl ⟨j1,y11,ak,q12⟩,q13,q14,q15,h14.trans quot⟩
  · rcases p with ⟨j1,ys,ak,q12,q13,q14,q15,quot⟩
    exact ⟨j,y,a,b,c,d,yy,aa,ba,ca,da,q11,h11,h13zero,
      Or.inr (Or.inl ⟨j1,ys,ak,q12⟩),q13,q14,q15,h14.trans quot⟩
  · rcases p with ⟨j2,y1,ak,q12,q13,q14,q15,quot⟩
    exact ⟨j,y,a,b,c,d,yy,aa,ba,ca,da,q11,h11,h13zero,
      Or.inr (Or.inr (Or.inl ⟨j2,y1,ak,q12⟩)),q13,q14,q15,h14.trans quot⟩
  · rcases p with ⟨j2,ys,ak,q12,q13,q14,q15,quot⟩
    exact ⟨j,y,a,b,c,d,yy,aa,ba,ca,da,q11,h11,h13zero,
      Or.inr (Or.inr (Or.inr ⟨j2,ys,ak,q12⟩)),q13,q14,q15,h14.trans quot⟩
  · rcases p with ⟨_j2,_source,b0,c0,q12,q13,_q14,_q15,_quot⟩
    exact False.elim (Terminal11ZeroFiveBad.caps_phase11_zero_five_bad_excluded
      width rows hc base hb hw k.val q12 q13 (ba.symm.trans b0) (ca.symm.trans c0))

theorem caps_phase13_low11_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    (rows.getD (base+13) []).take 4=[8,6,6,8] ∧
    highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3=0 ∧
    highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 3=1 := by
  obtain ⟨_j,_y,_a,_b,_c,_d,_yy,_aa,_ba,_ca,_da,_q11,_h11,h13,_p,q13,_q14,_q15,h14⟩ :=
    caps_phase11_zero_five_good_profile width rows hc base hb hw k hentry
  exact ⟨q13,h13,h14⟩

theorem caps_phase13_low11_eight_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    ∃ c : Fin 2,
      c.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4 ∧
      (rows.getD (base+13) []).take 4=[8,6,6,8] ∧
      highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3=0 ∧
      highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 3=1 ∧
      highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 4=1 ∧
      (rows.getD (base+14) []).take 4=[17,12,12,16+c.val] ∧
      (rows.getD (base+15) []).take 4=[8,11,6,10+c.val] ∧
      (rows.getD (base+16) []).take 4=[17,2,14,1+2*c.val] ∧
      (rows.getD (base+17) []).take 3=[10,7,6+2*c.val] ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=c.val := by
  obtain ⟨_j,_y,_a,_b,c,_d,_yy,_aa,_ba,ca,_da,_q11,_h11,h13,_p,q13,q14,q15,h14⟩ :=
    caps_phase11_zero_five_good_profile width rows hc base hb hw k hentry
  have future := Terminal13LowFourth.caps_phase15_low11_future
    width rows hc base hb (by omega) k hentry
  rcases future.2 with low | high
  · have eqn := congrArg (fun q : List Nat => q.getD 3 0) (q15.symm.trans low.1)
    have c0 : c.val=0 := by change 10+c.val=10 at eqn; omega
    exact ⟨c,ca,q13,h13,h14,future.1,q14,q15,
      by simpa only [c0] using low.2.1,
      by simpa only [c0] using low.2.2.1,
      by simpa only [c0] using low.2.2.2⟩
  · have eqn := congrArg (fun q : List Nat => q.getD 3 0) (q15.symm.trans high.1)
    have c1 : c.val=1 := by change 10+c.val=11 at eqn; omega
    exact ⟨c,ca,q13,h13,h14,future.1,q14,q15,
      by simpa only [c1] using high.2.1,
      by simpa only [c1] using high.2.2.1,
      by simpa only [c1] using high.2.2.2⟩

#print axioms caps_phase11_zero_five_good_profile
#print axioms caps_phase13_low11_eight
#print axioms caps_phase13_low11_eight_future
end W20ScalarT240.Terminal11ZeroFiveFifthClosed
