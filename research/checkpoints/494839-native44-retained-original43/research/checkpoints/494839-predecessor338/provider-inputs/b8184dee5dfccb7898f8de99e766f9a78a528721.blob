import P196.W20ScalarT240.Terminal45TripleFutureAlgebra
import P196.W20ScalarT240.Terminal41TripleFutureActual
import P196.W20ScalarT240.Terminal49PairFutureActual
import P196.W20ScalarT240.Terminal25WidthBoundary

namespace W20ScalarT240.Terminal45TripleFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤49) : base+t<240 := by omega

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

private theorem carry_gate (q : List Nat) (input i oldCut lastCut value : Nat)
    (hi : i<q.length)
    (hold : highCarryAt q input i=oldCut)
    (hlast : highCarryAt q input (i+1)=lastCut)
    (hvalue : q.getD i 0=value) : (value+lastCut)/10=oldCut := by
  have recurrence := highCarryAt_eq q input i hi
  rw [hold,hlast,hvalue] at recurrence
  exact recurrence.symm

private theorem common_complement (j k a : Nat)
    (hj : j+a=1) (hk : k+a=1) : j=k := by omega

private theorem gate_complement (q j a : Nat)
    (hq : q=a) (hj : j+a=1) : q+j=1 := by omega

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (j r : Fin 2) (x : Fin 19) (a b c d p h : Fin 2) : Prop where
  jcut : j.val=highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2
  rcut : r.val=highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 2
  xval : x.val=(rows.getD (base+45) []).getD 2 0
  acut : a.val=highCarryAt (rows.getD (base+45) []) (scalarCarry (base+45)) 3
  bcut : b.val=highCarryAt (rows.getD (base+46) []) (scalarCarry (base+46)) 3
  ccut : c.val=highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 3
  dcut : d.val=highCarryAt (rows.getD (base+48) []) (scalarCarry (base+48)) 3
  pcut : p.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2
  hcut : h.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 2
  q45 : (rows.getD (base+45) []).take 3=[4+5*j.val,5+2*r.val,x.val]
  q46 : (rows.getD (base+46) []).take 3=row46 j r x a
  q47 : (rows.getD (base+47) []).take 3=row47 j r x a b
  q48 : (rows.getD (base+48) []).take 3=row48 j r x a b c
  q49 : (rows.getD (base+49) []).take 2=row49 j r x a b c d
  gate45 : (x.val+a.val)/10+j.val=1
  gate47 : ((row47 j r x a b).getD 2 0+c.val)/10=r.val
  gate49 : (row49 j r x a b c d).getD 1 0+5*p.val=6+2*h.val
  ordered : j.val=1 → r.val=1
  reduced : Profile j.val r.val x.val a.val b.val c.val p.val h.val
    ((rows.getD (base+46) []).take 3) ((rows.getD (base+47) []).take 3)
    ((rows.getD (base+48) []).take 3) ((rows.getD (base+49) []).take 2)
  early : ∃ v45 : Fin 19, ∃ a45 b45 d45 : Fin 2,
    Terminal45PairFuture.ActualProfile rows base j v45 a45 b45 r d45
  late : ∃ v49 : Fin 19, ∃ b49 d49 : Fin 2,
    Terminal49PairFuture.ActualProfile rows base v49 p b49 h d49

theorem caps_phase45_triple_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ j r : Fin 2, ∃ x : Fin 19, ∃ a b c d p h : Fin 2,
      ActualProfile rows base j r x a b c d p h := by
  have hw : 3≤width := Nat.le_trans (by decide)
    (Terminal25WidthBoundary.caps_width_four width rows hc)
  obtain ⟨j,v45,a45,b45,r,d45,early⟩ :=
    Terminal45PairFuture.caps_phase45_pair_profile width rows hc base hb
  have shared : highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2+
      a45.val=1 := by
    simpa only [early.acut] using
      Terminal45PairFuture.caps_phase45_cut2_complement_phase43 width rows hc base hb
  have jcut : j.val=highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2 :=
    common_complement _ _ _ early.reduced.1 shared
  have ordered : j.val=1 → r.val=1 := by
    intro hj
    exact early.ccut.trans
      (Terminal41TripleFuture.caps_phase43_one_forces_phase47_one
        width rows hc base hb (jcut.symm.trans hj))
  have pair45 : (rows.getD (base+45) []).take 2=[4+5*j.val,5+2*r.val] := by
    rw [early.q45,early.reduced.2.1]
  have pair46 := early.reduced.2.2.1
  have pair47 := early.reduced.2.2.2.1
  have pair48 := early.reduced.2.2.2.2.1
  obtain ⟨v49,p,b49,h,d49,late⟩ :=
    Terminal49PairFuture.caps_phase49_pair_profile width rows hc base hb
  have lateEquation := Terminal49PairFuture.profile_formula
    v49.val p.val h.val _ _ _ _ late.reduced

  have ports45 := edge_ports width (base+45) _ _
    (actual_edge width rows hc (base+45) (phase_lt base 45 hb (by decide)))
  have ports47 := edge_ports width (base+47) _ _
    (actual_edge width rows hc (base+47) (phase_lt base 47 hb (by decide)))
  let x := (rows.getD (base+45) []).getD 2 0
  have q45raw : (rows.getD (base+45) []).take 3=[4+5*j.val,5+2*r.val,x] := by
    calc
      _ = (rows.getD (base+45) []).take 2 ++ [x] :=
        take_succ_getD _ 2 (by rw [ports45.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [4+5*j.val,5+2*r.val,x] := congrArg (fun q : List Nat => q ++ [x]) pair45
  have xb : x≤18 := ports45.2.2.1 x (List.mem_of_mem_take (by rw [q45raw]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  have q45 : (rows.getD (base+45) []).take 3=[4+5*j.val,5+2*r.val,X.val] := q45raw

  obtain ⟨a,araw,e45⟩ := caps_forward_prefix width rows hc base hb
    45 (by decide) 3 (by decide) hw 3 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+45) []) (scalarCarry (base+45)) 3 := araw
  have q46 : (rows.getD (base+46) []).take 3=row46 j r X a := by
    change (rows.getD (base+46) []).take 3=
      (step 45 ((rows.getD (base+45) []).take 3) a.val).take 3 at e45
    rw [q45] at e45
    exact e45
  obtain ⟨b,braw,e46⟩ := caps_forward_prefix width rows hc base hb
    46 (by decide) 3 (by decide) hw 3 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+46) []) (scalarCarry (base+46)) 3 := braw
  have q47 : (rows.getD (base+47) []).take 3=row47 j r X a b := by
    change (rows.getD (base+47) []).take 3=
      (step 46 ((rows.getD (base+46) []).take 3) b.val).take 3 at e46
    rw [q46] at e46
    exact e46
  obtain ⟨c,craw,e47⟩ := caps_forward_prefix width rows hc base hb
    47 (by decide) 3 (by decide) hw 3 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 3 := craw
  have q48 : (rows.getD (base+48) []).take 3=row48 j r X a b c := by
    change (rows.getD (base+48) []).take 3=
      (step 47 ((rows.getD (base+47) []).take 3) c.val).take 3 at e47
    rw [q47] at e47
    exact e47
  obtain ⟨d,draw,e48⟩ := caps_forward_prefix width rows hc base hb
    48 (by decide) 3 (by decide) hw 2 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+48) []) (scalarCarry (base+48)) 3 := draw
  have q49 : (rows.getD (base+49) []).take 2=row49 j r X a b c d := by
    change (rows.getD (base+49) []).take 2=
      (step 48 ((rows.getD (base+48) []).take 3) d.val).take 2 at e48
    rw [q48] at e48
    exact e48

  have quotient45 : (X.val+a.val)/10=a45.val :=
    carry_gate (rows.getD (base+45) []) (scalarCarry (base+45)) 2 a45.val a.val X.val
      (by rw [ports45.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      early.acut.symm acut.symm rfl
  have gate45 : (X.val+a.val)/10+j.val=1 :=
    gate_complement _ _ _ quotient45 early.reduced.1
  have gate47 : ((row47 j r X a b).getD 2 0+c.val)/10=r.val :=
    carry_gate (rows.getD (base+47) []) (scalarCarry (base+47)) 2 r.val c.val _
      (by rw [ports47.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      early.ccut.symm ccut.symm (take_value _ _ 3 2 (by decide) q47)
  have small46 : (row46 j r X a).take 2=[9,11+4*r.val] := by
    rw [←q46,List.take_take]; exact pair46
  have small47 : (row47 j r X a b).take 2=[13,1+4*r.val] := by
    rw [←q47,List.take_take]; exact pair47
  have small48 : (row48 j r X a b c).take 2=[7,3+9*r.val] := by
    rw [←q48,List.take_take]; exact pair48
  have head49 : headDigit (row49 j r X a b c d)=10 :=
    congrArg headDigit (q49.symm.trans late.q49)
  have gate49 : (row49 j r X a b c d).getD 1 0+5*p.val=6+2*h.val := by
    rw [←q49,late.q49]
    exact lateEquation
  have checked := certificate j r X a b c d p h ordered gate45 gate47
    small46 small47 small48 head49 gate49
  have reduced : Profile j.val r.val X.val a.val b.val c.val p.val h.val
      ((rows.getD (base+46) []).take 3) ((rows.getD (base+47) []).take 3)
      ((rows.getD (base+48) []).take 3) ((rows.getD (base+49) []).take 2) := by
    rw [q46,q47,q48,q49]
    exact checked
  exact ⟨j,r,X,a,b,c,d,p,h,{
    jcut := jcut, rcut := early.ccut, xval := rfl,
    acut := acut, bcut := bcut, ccut := ccut, dcut := dcut,
    pcut := late.acut, hcut := late.ccut,
    q45 := q45, q46 := q46, q47 := q47, q48 := q48, q49 := q49,
    gate45 := gate45, gate47 := gate47, gate49 := gate49, ordered := ordered,
    reduced := reduced, early := ⟨v45,a45,b45,d45,early⟩,
    late := ⟨v49,b49,d49,late⟩ }⟩

theorem caps_phase45_third_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ThirdCover
      (highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2)
      (highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 2)
      ((rows.getD (base+45) []).getD 2 0) := by
  obtain ⟨j,r,x,a,b,c,d,p,h,info⟩ := caps_phase45_triple_profile width rows hc base hb
  simpa only [info.jcut,info.rcut,info.xval] using info.reduced.1

theorem caps_phase49_one_forces_phase47_phase51_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hp : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 2=1) :
    highCarryAt (rows.getD (base+47) []) (scalarCarry (base+47)) 2=1 ∧
    highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 2=1 := by
  obtain ⟨j,r,x,a,b,c,d,p,h,info⟩ := caps_phase45_triple_profile width rows hc base hb
  have both := profile_carry_one j.val r.val x.val a.val b.val c.val p.val h.val
    _ _ _ _ info.reduced (info.pcut.trans hp)
  exact ⟨info.rcut.symm.trans both.1,info.hcut.symm.trans both.2⟩

#print axioms caps_phase45_triple_profile
#print axioms caps_phase45_third_cover
#print axioms caps_phase49_one_forces_phase47_phase51_one
end W20ScalarT240.Terminal45TripleFuture
