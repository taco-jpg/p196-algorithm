import P196.W20ScalarT240.Terminal29FourthAlgebra
import P196.W20ScalarT240.Terminal25TenFullActual
import P196.W20ScalarT240.Terminal29TripleFutureActual
import P196.W20ScalarT240.Terminal33TripleFutureActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal29Fourth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤33) : base+t<240 := by omega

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
    (i : Fin 2) (x : Fin 19) (a b c d u v : Fin 2) : Prop where
  xval : x.val=(rows.getD (base+29) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 4
  bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 4
  ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 4
  dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 4
  ucut : u.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2
  vcut : v.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2
  q29 : (rows.getD (base+29) []).take 4=[17,11,12+i.val,x.val]
  q30 : (rows.getD (base+30) []).take 4=row30 i x a
  q31 : (rows.getD (base+31) []).take 4=row31 i x a b
  q32 : (rows.getD (base+32) []).take 4=row32 i x a b c
  q33 : (rows.getD (base+33) []).take 3=row33 i x a b c d
  gate31 : ((row31 i x a b).getD 3 0+c.val)/10=1
  reduced : Profile i.val x.val a.val d.val u.val v.val
    ((rows.getD (base+33) []).getD 2 0) ((rows.getD (base+32) []).take 4)
  bad_next : Bad33 u.val v.val ((rows.getD (base+33) []).getD 2 0) →
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=1

theorem caps_phase29_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ i : Fin 2, ∃ x : Fin 19, ∃ a b c d u v : Fin 2,
      ActualProfile rows base i x a b c d u v := by
  have hw := Terminal25WidthBoundary.caps_width_four width rows hc
  have two := Terminal25TenFull.caps_phase29_two_prefixes width rows hc base hb
  obtain ⟨i,three29⟩ : ∃ i : Fin 2,
      (rows.getD (base+29) []).take 3=[17,11,12+i.val] := by
    rcases two with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨u,v,z,e,f,g,h,k,s⟩ :=
    Terminal33TripleFuture.caps_phase33_triple_profile width rows hc base hb
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide)))
  have ports31 := edge_ports width (base+31) _ _
    (actual_edge width rows hc (base+31) (phase_lt base 31 hb (by decide)))
  let x := (rows.getD (base+29) []).getD 3 0
  have q29raw : (rows.getD (base+29) []).take 4=[17,11,12+i.val,x] := by
    calc
      _ = (rows.getD (base+29) []).take 3 ++ [x] :=
        take_succ_getD _ 3 (by rw [ports29.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [17,11,12+i.val,x] := congrArg (fun q : List Nat => q ++ [x]) three29
  have xb : x≤18 := ports29.2.2.1 x (List.mem_of_mem_take (by rw [q29raw]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  have q29 : (rows.getD (base+29) []).take 4=[17,11,12+i.val,X.val] := q29raw
  obtain ⟨a,araw,e29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 4 (by decide) hw 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 4 := araw
  have q30 : (rows.getD (base+30) []).take 4=row30 i X a := by
    change (rows.getD (base+30) []).take 4=
      (step 29 ((rows.getD (base+29) []).take 4) a.val).take 4 at e29
    rw [q29] at e29
    exact e29
  obtain ⟨b,braw,e30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 4 (by decide) hw 4 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 4 := braw
  have q31 : (rows.getD (base+31) []).take 4=row31 i X a b := by
    change (rows.getD (base+31) []).take 4=
      (step 30 ((rows.getD (base+30) []).take 4) b.val).take 4 at e30
    rw [q30] at e30
    exact e30
  obtain ⟨c,craw,e31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 4 (by decide) hw 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 4 := craw
  have q32 : (rows.getD (base+32) []).take 4=row32 i X a b c := by
    change (rows.getD (base+32) []).take 4=
      (step 31 ((rows.getD (base+31) []).take 4) c.val).take 4 at e31
    rw [q31] at e31
    exact e31
  obtain ⟨d,draw,e32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 4 (by decide) hw 3 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 4 := draw
  have q33 : (rows.getD (base+33) []).take 3=row33 i X a b c d := by
    change (rows.getD (base+33) []).take 3=
      (step 32 ((rows.getD (base+32) []).take 4) d.val).take 3 at e32
    rw [q32] at e32
    exact e32
  have gate31 : ((row31 i X a b).getD 3 0+c.val)/10=1 :=
    carry_gate (rows.getD (base+31) []) (scalarCarry (base+31)) 3 1 c.val _
      (by rw [ports31.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      (Terminal29TripleFuture.caps_phase31_cut3_one width rows hc base hb)
      ccut.symm (take_value _ _ 4 3 (by decide) q31)
  have small33 : (row33 i X a b c d).take 2=[10,1+4*u.val+2*v.val] := by
    rw [←q33]
    have crop := congrArg (List.take 2) s.q33
    exact crop
  have val33 : (rows.getD (base+33) []).getD 2 0=(row33 i X a b c d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) q33
  have cover33 : Terminal33TripleFuture.ThirdCover
      u.val v.val ((row33 i X a b c d).getD 2 0) := by
    rw [←val33,←s.xval]
    exact s.reduced.1
  have checked := certificate i X a b c d u v gate31 small33 cover33
  have reduced : Profile i.val X.val a.val d.val u.val v.val
      ((rows.getD (base+33) []).getD 2 0) ((rows.getD (base+32) []).take 4) := by
    rw [val33,q32]
    exact checked
  have bad_next : Bad33 u.val v.val ((rows.getD (base+33) []).getD 2 0) →
      highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=1 := by
    intro bad
    have badz : Bad33 u.val v.val z.val := by
      rw [s.xval]
      exact bad
    have one := tail_bad_cut u.val v.val z.val e.val g.val k.val
      _ _ _ s.reduced.2.2 badz
    exact s.acut.symm.trans one
  exact ⟨i,X,a,b,c,d,u,v,{
    xval := rfl, acut := acut, bcut := bcut, ccut := ccut, dcut := dcut,
    ucut := s.ucut, vcut := s.vcut, q29 := q29, q30 := q30,
    q31 := q31, q32 := q32, q33 := q33, gate31 := gate31,
    reduced := reduced, bad_next := bad_next }⟩

private theorem moving_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+32)-1=base+31 ∧ (base+31+1)%240=base+32 ∧
    (base+32+1)%240=base+33 ∧ base+31<240 ∧ base+32<240 ∧
    clock ((base+32)-1)=0 ∧ advance ((base+32)-1)≠1 ∧
    clock (base+32)=1 ∧ advance (base+32)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low_exit_zero (l v : Nat) (hl : l≤1) (hv : v≤1) :
    (norm [18,1,4+2*v,9] l).2=0 := by
  have ll : l=0 ∨ l=1 := by omega
  have vv : v=0 ∨ v=1 := by omega
  rcases ll with rfl | rfl <;> rcases vv with rfl | rfl <;> rfl

theorem caps_phase32_bad_prefix_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (v : Fin 2)
    (q32 : (rows.getD (base+32) []).take 4=[18,1,4+2*v.val,9])
    (cut32 : highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 4=1)
    (cut33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=1) : False := by
  have hw := Terminal25WidthBoundary.caps_width_four width rows hc
  obtain ⟨prev,next31,next32,lt31,lt32,clockA,advanceA,clockB,advanceB⟩ :=
    moving_phases base hb
  have edgeA0 := actual_edge width rows hc (base+31) lt31
  have edgeA : edgeB width ((base+32)-1) (rows.getD (base+31) [])
      (rows.getD (base+32) [])=true := by
    simpa only [prev,next31] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+32) lt32
  have edgeB' : edgeB width (base+32) (rows.getD (base+32) [])
      (rows.getD (base+33) [])=true := by
    simpa only [next32] using edgeB0
  have lo : lowCarryAt (rows.getD (base+32) [])
      (leftLow (base+32) (cut (base+32))) 4=0 := by
    change (norm ((rows.getD (base+32) []).take 4)
      (leftLow (base+32) (cut (base+32)))).2=0
    rw [q32]
    exact low_exit_zero _ v.val (leftLow_le_one _ _) (Nat.le_of_lt_succ v.isLt)
  have ports := edge_ports width (base+32) _ _ edgeB'
  have value32 : (rows.getD (base+32) []).getD 3 0=9 :=
    take_value _ _ 4 3 (by decide) q32
  have prevB : highDigitAt (rows.getD (base+32) []) (scalarCarry (base+32)) 3=0 := by
    rw [highDigitAt_eq _ _ 3 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+32) []).getD 3 0+
      highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 4)%10=0
    rw [value32,cut32]
  have nextCut : highCarryAt (rows.getD (base+33) [])
      (scalarCarry ((base+32+1)%240)) (4-1)=1 := by
    simpa only [next32] using cut33
  exact MovingColumnTrap.moving_no_trap width (base+32)
    (rows.getD (base+31) []) (rows.getD (base+32) []) (rows.getD (base+33) [])
    edgeA edgeB' clockA advanceA clockB advanceB
    4 (by decide) hw lo cut32 nextCut prevB

theorem caps_phase33_bad_cases_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ¬Bad33
      (highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2)
      (highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2)
      ((rows.getD (base+33) []).getD 2 0) := by
  intro bad
  obtain ⟨i,x,a,b,c,d,u,v,p⟩ := caps_phase29_fourth_profile width rows hc base hb
  have typed : Bad33 u.val v.val ((rows.getD (base+33) []).getD 2 0) := by
    rw [p.ucut,p.vcut]
    exact bad
  obtain ⟨d1,fixed32⟩ := p.reduced.2.2 typed
  exact caps_phase32_bad_prefix_excluded width rows hc base hb v fixed32
    (p.dcut.symm.trans d1) (p.bad_next typed)

theorem caps_phase29_third_phase33_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+29) []).getD 2 0=
      12+highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2 := by
  obtain ⟨i,x,a,b,c,d,u,v,p⟩ := caps_phase29_fourth_profile width rows hc base hb
  have val29 : (rows.getD (base+29) []).getD 2 0=12+i.val :=
    take_value _ _ 4 2 (by decide) p.q29
  rw [←p.ucut,p.reduced.1]
  exact val29

#print axioms caps_phase29_fourth_profile
#print axioms caps_phase32_bad_prefix_excluded
#print axioms caps_phase33_bad_cases_excluded
#print axioms caps_phase29_third_phase33_cut
end W20ScalarT240.Terminal29Fourth
