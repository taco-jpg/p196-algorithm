import P196.W20ScalarT240.Terminal21EightTenTailActual
import P196.W20ScalarT240.Terminal29FourthActual

namespace W20ScalarT240.Terminal25TenZeroReturn
open ExceptionalPrefix Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem zero_of_twelve_add (i : Nat) (h : 12=12+i) : i=0 := by omega

private theorem quotient_one (x a : Nat) (lower : 14≤x) (upper : x≤18)
    (ha : a≤1) : (x+a)/10=1 := by omega

structure ZeroReturnProfile (rows : List (List Nat)) (base : Nat) : Prop where
  fifth : ∃ q : Fin 19, ∃ A B C D : Fin 2,
    Terminal21EightTenTail.FifthActualProfile rows base q A B C D ∧ q.val=0
  fourth : ∃ i : Fin 2, ∃ x : Fin 19, ∃ a b c d u v : Fin 2,
    Terminal29Fourth.ActualProfile rows base i x a b c d u v ∧
      i.val=0 ∧ u.val=0 ∧ v.val=1
  q29 : (rows.getD (base+29) []).take 3=[17,11,12]
  lower29 : 14≤(rows.getD (base+29) []).getD 3 0
  upper29 : (rows.getD (base+29) []).getD 3 0≤18
  cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2=0
  cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2=1
  q33 : (rows.getD (base+33) []).take 2=[10,3]
  q34 : (rows.getD (base+34) []).take 2=[1,7]
  q35 : (rows.getD (base+35) []).take 2=[6,8]
  q36 : (rows.getD (base+36) []).take 2=[13,17]

theorem caps_phase25_ten_one_zero_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hpref : (rows.getD (base+25) []).take 5=[8,12,10,1,0]) :
    ZeroReturnProfile rows base := by
  have pref4 : (rows.getD (base+25) []).take 4=[8,12,10,1] := by
    have crop := congrArg (List.take 4) hpref
    simpa only [List.take_take] using crop
  obtain ⟨q,A,B,C,D,p⟩ :=
    Terminal21EightTenTail.caps_phase25_ten_one_fifth_profile
      width rows hc base hb hw pref4
  have qzero : q.val=0 :=
    p.qval.trans (take_value _ _ 5 4 (by decide) hpref)
  have bounds := p.zero_return qzero
  have fourth25 : (rows.getD (base+25) []).getD 3 0=1 :=
    take_value _ _ 4 3 (by decide) pref4
  obtain ⟨_cut25,_cut27,_q26,_q27,_q28,q29⟩ :=
    Terminal17FifteenOuter.ten_one_future _ _ _ _ _ _ _ _ p.original fourth25
  obtain ⟨i,x,a,b,c,d,u,v,r⟩ :=
    Terminal29Fourth.caps_phase29_fourth_profile width rows hc base hb
  have third29 : (rows.getD (base+29) []).getD 2 0=12 :=
    take_value _ _ 3 2 (by decide) q29
  have value29 : (rows.getD (base+29) []).getD 2 0=12+i.val :=
    take_value _ _ 4 2 (by decide) r.q29
  have izero : i.val=0 := zero_of_twelve_add _ (third29.symm.trans value29)
  have uzero : u.val=0 := r.reduced.1.trans izero
  have lower : 14≤x.val := by rw [r.xval]; exact bounds.1
  have upper : x.val≤18 := by rw [r.xval]; exact bounds.2
  have vone : v.val=1 :=
    r.reduced.2.1.trans (quotient_one x.val a.val lower upper (Nat.le_of_lt_succ a.isLt))
  have cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2=0 :=
    r.ucut.symm.trans uzero
  have cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2=1 :=
    r.vcut.symm.trans vone
  obtain ⟨aa,cc,aacut,cccut,_pair,pair33,pair34,pair35,pair36⟩ :=
    Terminal33PairFuture.caps_phase33_pair_profile width rows hc base hb
  have aazero : aa.val=0 := aacut.trans cut33
  have ccone : cc.val=1 := cccut.trans cut35
  exact {
    fifth := ⟨q,A,B,C,D,p,qzero⟩
    fourth := ⟨i,x,a,b,c,d,u,v,r,izero,uzero,vone⟩
    q29 := q29
    lower29 := bounds.1
    upper29 := bounds.2
    cut33 := cut33
    cut35 := cut35
    q33 := by simpa only [aazero,ccone] using pair33
    q34 := by simpa only [aazero,ccone] using pair34
    q35 := by simpa only [ccone] using pair35
    q36 := by simpa only [ccone] using pair36 }

theorem caps_phase25_ten_one_zero_late_cuts
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hpref : (rows.getD (base+25) []).take 5=[8,12,10,1,0]) :
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2=0 ∧
    highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2=1 := by
  have p := caps_phase25_ten_one_zero_return width rows hc base hb hw hpref
  exact ⟨p.cut33,p.cut35⟩

theorem caps_low11_high13_fifteen_eight_zero_late_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8)
    (last : (rows.getD (base+21) []).getD 5 0=8 ∨
      (rows.getD (base+21) []).getD 5 0=9) :
    Terminal21EightTenTail.PriorEntry rows base ∧
    Terminal21EightTenTail.DownstreamProfile rows base ∧
    ZeroReturnProfile rows base := by
  obtain ⟨prior,z,a,b,c,d,q,A,B,C,D,p,r,selected⟩ :=
    Terminal21EightTenTail.caps_low11_high13_fifteen_eight_downstream_profile
      width rows hc base hb k11 hentry h13one hv v21
  have qzero : q.val=0 := by
    rcases last with eight | nine
    · exact (Terminal21EightTenTail.eight_carry_one _ _ _ _ _ _ selected
        (p.zval.trans eight)).2
    · exact (Terminal21EightTenTail.nine_carry_zero _ _ _ _ _ _ selected
        (p.zval.trans nine)).2.2.2.2
  have q25 : (rows.getD (base+25) []).take 5=[8,12,10,1,0] := by
    simpa only [qzero] using r.q25
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) hw7
  exact ⟨prior,⟨z,a,b,c,d,q,A,B,C,D,p,r,selected⟩,
    caps_phase25_ten_one_zero_return width rows hc base hb hw5 q25⟩

#print axioms caps_phase25_ten_one_zero_return
#print axioms caps_phase25_ten_one_zero_late_cuts
#print axioms caps_low11_high13_fifteen_eight_zero_late_return
end W20ScalarT240.Terminal25TenZeroReturn
