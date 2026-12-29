import P196.W20ScalarT240.Terminal41TripleFutureAlgebra
import P196.W20ScalarT240.Terminal45PairFutureActual
import P196.W20ScalarT240.Terminal37TripleFutureActual
import P196.W20ScalarT240.Terminal25WidthBoundary

namespace W20ScalarT240.Terminal41TripleFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤45) : base+t<240 := by omega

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

private theorem take_head (q : List Nat) (n : Nat) (hn : 0<n) :
    headDigit (q.take n)=headDigit q := by
  cases n with
  | zero => omega
  | succ n => cases q <;> rfl

private theorem carry_gate (q : List Nat) (input i oldCut lastCut value : Nat)
    (hi : i<q.length)
    (hold : highCarryAt q input i=oldCut)
    (hlast : highCarryAt q input (i+1)=lastCut)
    (hvalue : q.getD i 0=value) : (value+lastCut)/10=oldCut := by
  have recurrence := highCarryAt_eq q input i hi
  rw [hold,hlast,hvalue] at recurrence
  exact recurrence.symm

private theorem regular_rows (v u w : Nat) (q42 q43 q44 q45 : List Nat)
    (p : Terminal41PairFuture.RegularProfile v u w q42 q43 q44 q45) :
    q42=[4,6+9*u+2*w] ∧ q43=[11,10+2*w] ∧
    q44=[3,1+5*w] ∧ headDigit q45=4+5*w := by
  rcases p with ⟨_,rfl,rfl,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨congrArg (fun n : Nat => [4,n])
      (show 8+9*u=6+9*u+2*1 from by omega),rfl,rfl,rfl⟩

private theorem head_index_injective (j w : Nat)
    (h : 4+5*j=4+5*w) : j=w := by omega

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (u w : Fin 2) (x : Fin 19) (a b c d h : Fin 2) : Prop where
  ucut : u.val=highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2
  wcut : w.val=highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2
  xval : x.val=(rows.getD (base+41) []).getD 2 0
  acut : a.val=highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 3
  bcut : b.val=highCarryAt (rows.getD (base+42) []) (scalarCarry (base+42)) 3
  ccut : c.val=highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 3
  dcut : d.val=highCarryAt (rows.getD (base+44) []) (scalarCarry (base+44)) 3
  hcut : h.val=highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 2
  q41 : (rows.getD (base+41) []).take 3=[2,3+4*u.val+w.val,x.val]
  q42 : (rows.getD (base+42) []).take 3=row42 u w x a
  q43 : (rows.getD (base+43) []).take 3=row43 u w x a b
  q44 : (rows.getD (base+44) []).take 3=row44 u w x a b c
  q45 : (rows.getD (base+45) []).take 2=row45 u w x a b c d
  gate41 : (x.val+a.val)/10=u.val
  gate43 : ((row43 u w x a b).getD 2 0+c.val)/10=w.val
  notBoth : ¬(u.val=1 ∧ w.val=1)
  reduced : Profile u.val w.val x.val a.val b.val c.val h.val
    ((rows.getD (base+42) []).take 3) ((rows.getD (base+43) []).take 3)
    ((rows.getD (base+44) []).take 3) ((rows.getD (base+45) []).take 2)
  early : ∃ v : Fin 19, ∃ b41 d41 : Fin 2,
    Terminal41PairFuture.ActualProfile rows base v u b41 w d41
  late : ∃ j : Fin 2, ∃ v45 : Fin 19, ∃ a45 b45 d45 : Fin 2,
    Terminal45PairFuture.ActualProfile rows base j v45 a45 b45 h d45

theorem caps_phase41_triple_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ u w : Fin 2, ∃ x : Fin 19, ∃ a b c d h : Fin 2,
      ActualProfile rows base u w x a b c d h := by
  have hw : 3≤width := Nat.le_trans (by decide)
    (Terminal25WidthBoundary.caps_width_four width rows hc)
  obtain ⟨v,u,b41,w,d41,early⟩ :=
    Terminal41PairFuture.caps_phase41_pair_profile width rows hc base hb
  have formula := Terminal41PairFuture.regular_formula v.val u.val w.val _ _ _ _ early.reduced
  have pair41 : (rows.getD (base+41) []).take 2=[2,3+4*u.val+w.val] :=
    early.q41.trans (congrArg (fun n : Nat => [2,n]) formula)
  obtain ⟨pair42,pair43,pair44,head45raw⟩ :=
    regular_rows v.val u.val w.val _ _ _ _ early.reduced
  have head45 : headDigit (rows.getD (base+45) [])=4+5*w.val := by
    simpa only [take_head _ 1 (by decide)] using head45raw
  obtain ⟨j,v45,a45,b45,h,d45,late⟩ :=
    Terminal45PairFuture.caps_phase45_pair_profile width rows hc base hb
  have sameHead : j.val=w.val :=
    head_index_injective j.val w.val (late.hval.symm.trans head45)
  have pair45 : (rows.getD (base+45) []).take 2=[4+5*w.val,5+2*h.val] := by
    rw [late.q45,sameHead,late.reduced.2.1]
  have notBoth : ¬(u.val=1 ∧ w.val=1) := by
    simpa only [early.acut,early.ccut] using
      Terminal37TripleFuture.caps_phase41_cuts_not_both_one width rows hc base hb

  have ports41 := edge_ports width (base+41) _ _
    (actual_edge width rows hc (base+41) (phase_lt base 41 hb (by decide)))
  have ports43 := edge_ports width (base+43) _ _
    (actual_edge width rows hc (base+43) (phase_lt base 43 hb (by decide)))
  let x := (rows.getD (base+41) []).getD 2 0
  have q41raw : (rows.getD (base+41) []).take 3=[2,3+4*u.val+w.val,x] := by
    calc
      _ = (rows.getD (base+41) []).take 2 ++ [x] :=
        take_succ_getD _ 2 (by rw [ports41.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [2,3+4*u.val+w.val,x] := congrArg (fun q : List Nat => q ++ [x]) pair41
  have xb : x≤18 := ports41.2.2.1 x (List.mem_of_mem_take (by rw [q41raw]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  have q41 : (rows.getD (base+41) []).take 3=[2,3+4*u.val+w.val,X.val] := q41raw

  obtain ⟨a,araw,e41⟩ := caps_forward_prefix width rows hc base hb
    41 (by decide) 3 (by decide) hw 3 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 3 := araw
  have q42 : (rows.getD (base+42) []).take 3=row42 u w X a := by
    change (rows.getD (base+42) []).take 3=
      (step 41 ((rows.getD (base+41) []).take 3) a.val).take 3 at e41
    rw [q41] at e41
    exact e41
  obtain ⟨b,braw,e42⟩ := caps_forward_prefix width rows hc base hb
    42 (by decide) 3 (by decide) hw 3 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+42) []) (scalarCarry (base+42)) 3 := braw
  have q43 : (rows.getD (base+43) []).take 3=row43 u w X a b := by
    change (rows.getD (base+43) []).take 3=
      (step 42 ((rows.getD (base+42) []).take 3) b.val).take 3 at e42
    rw [q42] at e42
    exact e42
  obtain ⟨c,craw,e43⟩ := caps_forward_prefix width rows hc base hb
    43 (by decide) 3 (by decide) hw 3 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 3 := craw
  have q44 : (rows.getD (base+44) []).take 3=row44 u w X a b c := by
    change (rows.getD (base+44) []).take 3=
      (step 43 ((rows.getD (base+43) []).take 3) c.val).take 3 at e43
    rw [q43] at e43
    exact e43
  obtain ⟨d,draw,e44⟩ := caps_forward_prefix width rows hc base hb
    44 (by decide) 3 (by decide) hw 2 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+44) []) (scalarCarry (base+44)) 3 := draw
  have q45 : (rows.getD (base+45) []).take 2=row45 u w X a b c d := by
    change (rows.getD (base+45) []).take 2=
      (step 44 ((rows.getD (base+44) []).take 3) d.val).take 2 at e44
    rw [q44] at e44
    exact e44

  have gate41 : (X.val+a.val)/10=u.val :=
    carry_gate (rows.getD (base+41) []) (scalarCarry (base+41)) 2 u.val a.val X.val
      (by rw [ports41.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      early.acut.symm acut.symm rfl
  have gate43 : ((row43 u w X a b).getD 2 0+c.val)/10=w.val :=
    carry_gate (rows.getD (base+43) []) (scalarCarry (base+43)) 2 w.val c.val _
      (by rw [ports43.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      early.ccut.symm ccut.symm (take_value _ _ 3 2 (by decide) q43)
  have small42 : (row42 u w X a).take 2=[4,6+9*u.val+2*w.val] := by
    rw [←q42,List.take_take]; exact pair42
  have small43 : (row43 u w X a b).take 2=[11,10+2*w.val] := by
    rw [←q43,List.take_take]; exact pair43
  have small44 : (row44 u w X a b c).take 2=[3,1+5*w.val] := by
    rw [←q44,List.take_take]; exact pair44
  have checked := certificate u w X a b c d h notBoth gate41 gate43
    small42 small43 small44 (q45.symm.trans pair45)
  have reduced : Profile u.val w.val X.val a.val b.val c.val h.val
      ((rows.getD (base+42) []).take 3) ((rows.getD (base+43) []).take 3)
      ((rows.getD (base+44) []).take 3) ((rows.getD (base+45) []).take 2) := by
    rw [q42,q43,q44,q45]
    exact checked
  exact ⟨u,w,X,a,b,c,d,h,{
    ucut := early.acut, wcut := early.ccut, xval := rfl,
    acut := acut, bcut := bcut, ccut := ccut, dcut := dcut, hcut := late.ccut,
    q41 := q41, q42 := q42, q43 := q43, q44 := q44, q45 := q45,
    gate41 := gate41, gate43 := gate43, notBoth := notBoth, reduced := reduced,
    early := ⟨v,b41,d41,early⟩, late := ⟨j,v45,a45,b45,d45,late⟩ }⟩

theorem caps_phase41_third_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ThirdCover
      (highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 2)
      (highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2)
      ((rows.getD (base+41) []).getD 2 0) := by
  obtain ⟨u,w,x,a,b,c,d,h,p⟩ := caps_phase41_triple_profile width rows hc base hb
  simpa only [p.ucut,p.wcut,p.xval] using p.reduced.1

theorem caps_phase43_one_forces_phase47_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=1) :
    highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 2=1 := by
  obtain ⟨u,w,x,a,b,c,d,h,p⟩ := caps_phase41_triple_profile width rows hc base hb
  have h1 := profile_late_one u.val w.val x.val a.val b.val c.val h.val
    _ _ _ _ p.reduced (p.wcut.trans hw)
  exact p.hcut.symm.trans h1

#print axioms caps_phase41_triple_profile
#print axioms caps_phase41_third_cover
#print axioms caps_phase43_one_forces_phase47_one
end W20ScalarT240.Terminal41TripleFuture
