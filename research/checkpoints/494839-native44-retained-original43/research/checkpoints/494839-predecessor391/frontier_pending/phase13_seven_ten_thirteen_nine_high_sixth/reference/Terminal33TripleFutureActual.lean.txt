import P196.W20ScalarT240.Terminal33TripleFutureAlgebra
import P196.W20ScalarT240.Terminal33PairFutureActual
import P196.W20ScalarT240.Terminal37PairFutureActual
import P196.W20ScalarT240.Terminal25WidthBoundary

namespace W20ScalarT240.Terminal33TripleFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤36) : base+t<240 := by omega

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
    (u v : Fin 2) (x : Fin 19) (a b c d h : Fin 2) : Prop where
  ucut : u.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2
  vcut : v.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2
  xval : x.val=(rows.getD (base+33) []).getD 2 0
  acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3
  bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 3
  ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 3
  dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 3
  hcut : h.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2
  source_pair : Terminal33PairFuture.PairProfile
    ((rows.getD (base+33) []).getD 1 0) u.val v.val
  q33 : (rows.getD (base+33) []).take 3=[10,1+4*u.val+2*v.val,x.val]
  q34 : (rows.getD (base+34) []).take 3=row34 u v x a
  q35 : (rows.getD (base+35) []).take 3=row35 u v x a b
  q36 : (rows.getD (base+36) []).take 3=row36 u v x a b c
  q37 : (rows.getD (base+37) []).take 2=row37 u v x a b c d
  gate33 : (x.val+a.val)/10=u.val
  gate35 : ((row35 u v x a b).getD 2 0+c.val)/10=v.val
  reduced : Profile u.val v.val x.val a.val c.val h.val
    ((rows.getD (base+34) []).take 3) ((rows.getD (base+35) []).take 3)
    ((rows.getD (base+36) []).take 3) ((rows.getD (base+37) []).take 2)

theorem caps_phase33_triple_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ u v : Fin 2, ∃ x : Fin 19, ∃ a b c d h : Fin 2,
      ActualProfile rows base u v x a b c d h := by
  have hw : 3≤width := Nat.le_trans (by decide)
    (Terminal25WidthBoundary.caps_width_four width rows hc)
  obtain ⟨u,v,ucut,vcut,source_pair,pair33,pair34,pair35,pair36⟩ :=
    Terminal33PairFuture.caps_phase33_pair_profile width rows hc base hb
  obtain ⟨h,h39,hcut,_h39cut,_late,late37,_late38,_late39,_late40⟩ :=
    Terminal37PairFuture.caps_phase37_pair_profile width rows hc base hb
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have ports35 := edge_ports width (base+35) _ _
    (actual_edge width rows hc (base+35) (phase_lt base 35 hb (by decide)))
  let x := (rows.getD (base+33) []).getD 2 0
  have q33raw : (rows.getD (base+33) []).take 3=[10,1+4*u.val+2*v.val,x] := by
    calc
      _ = (rows.getD (base+33) []).take 2 ++ [x] :=
        take_succ_getD _ 2 (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [10,1+4*u.val+2*v.val,x] :=
        congrArg (fun q : List Nat => q ++ [x]) pair33
  have xb : x≤18 := ports33.2.2.1 x (List.mem_of_mem_take (by rw [q33raw]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  have xval : X.val=(rows.getD (base+33) []).getD 2 0 := rfl
  have q33 : (rows.getD (base+33) []).take 3=[10,1+4*u.val+2*v.val,X.val] := q33raw
  obtain ⟨a,araw,e33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 3 (by decide) hw 3 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3 := araw
  have q34 : (rows.getD (base+34) []).take 3=row34 u v X a := by
    change (rows.getD (base+34) []).take 3=
      (step 33 ((rows.getD (base+33) []).take 3) a.val).take 3 at e33
    rw [q33] at e33
    exact e33
  obtain ⟨b,braw,e34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 3 (by decide) hw 3 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 3 := braw
  have q35 : (rows.getD (base+35) []).take 3=row35 u v X a b := by
    change (rows.getD (base+35) []).take 3=
      (step 34 ((rows.getD (base+34) []).take 3) b.val).take 3 at e34
    rw [q34] at e34
    exact e34
  obtain ⟨c,craw,e35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 3 (by decide) hw 3 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 3 := craw
  have q36 : (rows.getD (base+36) []).take 3=row36 u v X a b c := by
    change (rows.getD (base+36) []).take 3=
      (step 35 ((rows.getD (base+35) []).take 3) c.val).take 3 at e35
    rw [q35] at e35
    exact e35
  obtain ⟨d,draw,e36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 3 (by decide) hw 2 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 3 := draw
  have q37 : (rows.getD (base+37) []).take 2=row37 u v X a b c d := by
    change (rows.getD (base+37) []).take 2=
      (step 36 ((rows.getD (base+36) []).take 3) d.val).take 2 at e36
    rw [q36] at e36
    exact e36
  have gate33 : (X.val+a.val)/10=u.val :=
    carry_gate (rows.getD (base+33) []) (scalarCarry (base+33)) 2 u.val a.val X.val
      (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      ucut.symm acut.symm rfl
  have gate35 : ((row35 u v X a b).getD 2 0+c.val)/10=v.val :=
    carry_gate (rows.getD (base+35) []) (scalarCarry (base+35)) 2 v.val c.val _
      (by rw [ports35.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      vcut.symm ccut.symm (take_value _ _ 3 2 (by decide) q35)
  have small34 : (row34 u v X a).take 2=[1,3+9*u.val+4*v.val] := by
    rw [←q34,List.take_take]
    exact pair34
  have small35 : (row35 u v X a b).take 2=[6,4+4*v.val] := by
    rw [←q35,List.take_take]
    exact pair35
  have small36 : (row36 u v X a b c).take 2=[13,8+9*v.val] := by
    rw [←q36,List.take_take]
    exact pair36
  have checked := certificate u v X a b c d h gate33 gate35
    small34 small35 small36 (q37.symm.trans late37)
  have reduced : Profile u.val v.val X.val a.val c.val h.val
      ((rows.getD (base+34) []).take 3) ((rows.getD (base+35) []).take 3)
      ((rows.getD (base+36) []).take 3) ((rows.getD (base+37) []).take 2) := by
    simpa only [q34,q35,q36,q37] using checked
  exact ⟨u,v,X,a,b,c,d,h,{
    ucut := ucut
    vcut := vcut
    xval := xval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    hcut := hcut
    source_pair := source_pair
    q33 := q33
    q34 := q34
    q35 := q35
    q36 := q36
    q37 := q37
    gate33 := gate33
    gate35 := gate35
    reduced := reduced }⟩

theorem caps_phase33_third_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ThirdCover
      (highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 2)
      (highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 2)
      ((rows.getD (base+33) []).getD 2 0) := by
  obtain ⟨u,v,x,a,b,c,d,h,p⟩ := caps_phase33_triple_profile width rows hc base hb
  simpa only [p.ucut,p.vcut,p.xval] using p.reduced.1

#print axioms caps_phase33_triple_profile
#print axioms caps_phase33_third_cover
end W20ScalarT240.Terminal33TripleFuture
