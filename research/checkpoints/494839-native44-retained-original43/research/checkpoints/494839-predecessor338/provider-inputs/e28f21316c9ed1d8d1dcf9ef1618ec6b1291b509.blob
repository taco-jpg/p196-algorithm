import P196.W20ScalarT240.Terminal37TripleFutureAlgebra
import P196.W20ScalarT240.Terminal37PairFutureActual
import P196.W20ScalarT240.Terminal41PairFutureActual
import P196.W20ScalarT240.Terminal25WidthBoundary

namespace W20ScalarT240.Terminal37TripleFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤43) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem carry_gate (q : List Nat) (input i oldCut newCut value : Nat)
    (hi : i<q.length)
    (hold : highCarryAt q input i=oldCut)
    (hnext : highCarryAt q input (i+1)=newCut)
    (hvalue : q.getD i 0=value) : (value+newCut)/10=oldCut := by
  have h := highCarryAt_eq q input i hi
  rw [hold,hnext,hvalue] at h
  exact h.symm

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (u : Fin 2) (x : Fin 19) (a b c d v w : Fin 2) : Prop where
  ucut : u.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2
  xval : x.val=(rows.getD (base+37) []).getD 2 0
  acut : a.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3
  bcut : b.val=highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 3
  ccut : c.val=highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3
  dcut : d.val=highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 3
  vcut : v.val=highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2
  wcut : w.val=highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2
  q37 : (rows.getD (base+37) []).take 3=[12,11+4*u.val,x.val]
  q38 : (rows.getD (base+38) []).take 3=row38 u x a
  q39 : (rows.getD (base+39) []).take 3=row39 u x a b
  q40 : (rows.getD (base+40) []).take 3=row40 u x a b c
  q41 : (rows.getD (base+41) []).take 2=row41 u x a b c d
  gate37 : (x.val+a.val)/10=u.val
  gate39 : ((row39 u x a b).getD 2 0+c.val)/10=1
  reduced : Profile u.val x.val a.val b.val c.val v.val w.val
    ((rows.getD (base+38) []).take 3) ((rows.getD (base+39) []).take 3)
    ((rows.getD (base+40) []).take 3) ((rows.getD (base+41) []).take 2)
  late : ∃ y : Fin 19, ∃ b41 d41 : Fin 2,
    Terminal41PairFuture.ActualProfile rows base y v b41 w d41

theorem caps_phase37_triple_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ u : Fin 2, ∃ x : Fin 19, ∃ a b c d v w : Fin 2,
      ActualProfile rows base u x a b c d v w := by
  have hw : 3≤width := Nat.le_trans (by decide)
    (Terminal25WidthBoundary.caps_width_four width rows hc)
  obtain ⟨u,c39,ucut,c39cut,old,pair37,pair38,pair39,pair40⟩ :=
    Terminal37PairFuture.caps_phase37_pair_profile width rows hc base hb
  have cut39 : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 2=1 :=
    c39cut.symm.trans old.2
  obtain ⟨y,v,b41,w,d41,s⟩ := Terminal41PairFuture.caps_phase41_pair_profile width rows hc base hb
  have formula41 := Terminal41PairFuture.regular_formula y.val v.val w.val _ _ _ _ s.reduced
  have pair41 : (rows.getD (base+41) []).take 2=[2,3+4*v.val+w.val] :=
    s.q41.trans (congrArg (fun n : Nat => [2,n]) formula41)
  have ports37 := edge_ports width (base+37) _ _
    (actual_edge width rows hc (base+37) (phase_lt base 37 hb (by decide)))
  have ports39 := edge_ports width (base+39) _ _
    (actual_edge width rows hc (base+39) (phase_lt base 39 hb (by decide)))
  let x := (rows.getD (base+37) []).getD 2 0
  have q37raw : (rows.getD (base+37) []).take 3=[12,11+4*u.val,x] := by
    calc
      _ = (rows.getD (base+37) []).take 2 ++ [x] :=
        take_succ_getD _ 2 (by rw [ports37.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [12,11+4*u.val,x] := congrArg (fun q : List Nat => q ++ [x]) pair37
  have xb : x≤18 := ports37.2.2.1 x (List.mem_of_mem_take (by rw [q37raw]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  have q37 : (rows.getD (base+37) []).take 3=[12,11+4*u.val,X.val] := q37raw

  obtain ⟨a,araw,e37⟩ := caps_forward_prefix width rows hc base hb
    37 (by decide) 3 (by decide) hw 3 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3 := araw
  have q38 : (rows.getD (base+38) []).take 3=row38 u X a := by
    change (rows.getD (base+38) []).take 3=
      (step 37 ((rows.getD (base+37) []).take 3) a.val).take 3 at e37
    rw [q37] at e37
    exact e37
  obtain ⟨b,braw,e38⟩ := caps_forward_prefix width rows hc base hb
    38 (by decide) 3 (by decide) hw 3 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 3 := braw
  have q39 : (rows.getD (base+39) []).take 3=row39 u X a b := by
    change (rows.getD (base+39) []).take 3=
      (step 38 ((rows.getD (base+38) []).take 3) b.val).take 3 at e38
    rw [q38] at e38
    exact e38
  obtain ⟨c,craw,e39⟩ := caps_forward_prefix width rows hc base hb
    39 (by decide) 3 (by decide) hw 3 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3 := craw
  have q40 : (rows.getD (base+40) []).take 3=row40 u X a b c := by
    change (rows.getD (base+40) []).take 3=
      (step 39 ((rows.getD (base+39) []).take 3) c.val).take 3 at e39
    rw [q39] at e39
    exact e39
  obtain ⟨d,draw,e40⟩ := caps_forward_prefix width rows hc base hb
    40 (by decide) 3 (by decide) hw 2 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 3 := draw
  have q41 : (rows.getD (base+41) []).take 2=row41 u X a b c d := by
    change (rows.getD (base+41) []).take 2=
      (step 40 ((rows.getD (base+40) []).take 3) d.val).take 2 at e40
    rw [q40] at e40
    exact e40
  have gate37 : (X.val+a.val)/10=u.val :=
    carry_gate (rows.getD (base+37) []) (scalarCarry (base+37)) 2 u.val a.val X.val
      (by rw [ports37.1]; exact Nat.lt_of_lt_of_le (by decide) hw) ucut.symm acut.symm rfl
  have gate39 : ((row39 u X a b).getD 2 0+c.val)/10=1 :=
    carry_gate (rows.getD (base+39) []) (scalarCarry (base+39)) 2 1 c.val _
      (by rw [ports39.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      cut39 ccut.symm (take_value _ _ 3 2 (by decide) q39)
  have small38 : (row38 u X a).take 2=[6,3+9*u.val] := by
    rw [←q38,List.take_take]; exact pair38
  have small39 : (row39 u X a b).take 2=[10,9] := by
    rw [←q39,List.take_take]; exact pair39
  have small40 : (row40 u X a b c).take 2=[2,0] := by
    rw [←q40,List.take_take]; exact pair40
  have checked := certificate u X a b c d v w gate37 gate39
    small38 small39 small40 (q41.symm.trans pair41)
  have reduced : Profile u.val X.val a.val b.val c.val v.val w.val
      ((rows.getD (base+38) []).take 3) ((rows.getD (base+39) []).take 3)
      ((rows.getD (base+40) []).take 3) ((rows.getD (base+41) []).take 2) := by
    rw [q38,q39,q40,q41]; exact checked
  exact ⟨u,X,a,b,c,d,v,w,{
    ucut := ucut, xval := rfl, acut := acut, bcut := bcut, ccut := ccut, dcut := dcut,
    vcut := s.acut, wcut := s.ccut, q37 := q37, q38 := q38, q39 := q39,
    q40 := q40, q41 := q41, gate37 := gate37, gate39 := gate39,
    reduced := reduced, late := ⟨y,b41,d41,s⟩ }⟩

theorem caps_phase37_third_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ThirdCover (highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2)
      ((rows.getD (base+37) []).getD 2 0) := by
  obtain ⟨u,x,a,b,c,d,v,w,p⟩ := caps_phase37_triple_profile width rows hc base hb
  have cover := profile_cover u.val x.val a.val b.val c.val v.val w.val _ _ _ _ p.reduced
  simpa only [p.ucut,p.xval] using cover

theorem caps_phase39_cut3_eq_phase43_cut2
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3=
      highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2 := by
  obtain ⟨u,x,a,b,c,d,v,w,p⟩ := caps_phase37_triple_profile width rows hc base hb
  exact p.ccut.symm.trans (p.reduced.1.symm.trans p.wcut)

private theorem shifted_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+38)-1=base+37 ∧ (base+37+1)%240=base+38 ∧
    (base+38+1)%240=base+39 ∧ base+37<240 ∧ base+38<240 ∧
    clock ((base+38)-1)=0 ∧ advance ((base+38)-1)≠1 ∧
    clock (base+38)=1 ∧ advance (base+38)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low_exit_zero (l : Nat) (hl : l≤1) : (norm [6,3,9] l).2=0 := by
  have cases : l=0 ∨ l=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem caps_phase38_six_three_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q38 : (rows.getD (base+38) []).take 3=[6,3,9])
    (cut38 : highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 3=1)
    (cut39 : highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3=1) : False := by
  have hw : 3≤width := Nat.le_trans (by decide)
    (Terminal25WidthBoundary.caps_width_four width rows hc)
  obtain ⟨prev,next37,next38,lt37,lt38,clockA,advanceA,clockB,advanceB⟩ :=
    shifted_phases base hb
  have edgeA0 := actual_edge width rows hc (base+37) lt37
  have edgeA : edgeB width ((base+38)-1) (rows.getD (base+37) [])
      (rows.getD (base+38) [])=true := by simpa only [prev,next37] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+38) lt38
  have edgeB' : edgeB width (base+38) (rows.getD (base+38) [])
      (rows.getD (base+39) [])=true := by simpa only [next38] using edgeB0
  have lo : lowCarryAt (rows.getD (base+38) [])
      (leftLow (base+38) (cut (base+38))) 3=0 := by
    change (norm ((rows.getD (base+38) []).take 3)
      (leftLow (base+38) (cut (base+38)))).2=0
    rw [q38]
    exact low_exit_zero _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+38) _ _ edgeB'
  have value38 : (rows.getD (base+38) []).getD 2 0=9 :=
    take_value _ _ 3 2 (by decide) q38
  have prevB : highDigitAt (rows.getD (base+38) []) (scalarCarry (base+38)) 2=0 := by
    rw [highDigitAt_eq _ _ 2 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+38) []).getD 2 0+
      highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 3)%10=0
    rw [value38,cut38]
  have nextCut : highCarryAt (rows.getD (base+39) [])
      (scalarCarry ((base+38+1)%240)) 3=1 := by simpa only [next38] using cut39
  exact ShiftedColumnTrap.shifted_no_trap width (base+38)
    (rows.getD (base+37) []) (rows.getD (base+38) []) (rows.getD (base+39) [])
    edgeA edgeB' clockA advanceA clockB advanceB 3 (by decide) hw lo cut38 nextCut prevB

theorem caps_phase41_cuts_not_both_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ¬(highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2=1 ∧
      highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=1) := by
  rintro ⟨vone,wone⟩
  obtain ⟨u,x,a,b,c,d,v,w,p⟩ := caps_phase37_triple_profile width rows hc base hb
  have v1 : v.val=1 := p.vcut.trans vone
  have w1 : w.val=1 := p.wcut.trans wone
  have route := profile_high_route u.val x.val a.val b.val c.val v.val w.val
    _ _ _ _ p.reduced v1
  have c1 : c.val=1 := route.2.2.2.symm.trans w1
  exact caps_phase38_six_three_nine_excluded width rows hc base hb route.2.2.1
    (p.bcut.symm.trans route.2.1) (p.ccut.symm.trans c1)

private theorem eight_forces_both (v w : Nat) (hv : v≤1) (hw : w≤1)
    (he : 3+4*v+w=8) : v=1 ∧ w=1 := by omega

theorem caps_phase41_second_ne_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+41) []).getD 1 0≠8 := by
  intro value8
  obtain ⟨u,x,a,b,c,d,v,w,p⟩ := caps_phase37_triple_profile width rows hc base hb
  have formula := Terminal41PairFuture.caps_phase41_second_formula width rows hc base hb
  have eq8 : 3+4*v.val+w.val=8 := by
    rw [p.vcut,p.wcut]
    exact formula.symm.trans value8
  have both := eight_forces_both v.val w.val
    (Nat.le_of_lt_succ v.isLt) (Nat.le_of_lt_succ w.isLt) eq8
  exact caps_phase41_cuts_not_both_one width rows hc base hb
    ⟨p.vcut.symm.trans both.1,p.wcut.symm.trans both.2⟩

#print axioms caps_phase37_triple_profile
#print axioms caps_phase37_third_cover
#print axioms caps_phase39_cut3_eq_phase43_cut2
#print axioms caps_phase38_six_three_nine_excluded
#print axioms caps_phase41_cuts_not_both_one
#print axioms caps_phase41_second_ne_eight
end W20ScalarT240.Terminal37TripleFuture

