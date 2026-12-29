import P196.W20ScalarT240.Terminal25ZeroZeroFourthFutureAlgebra
import P196.W20ScalarT240.Terminal25ZeroZeroFutureActual
import P196.W20ScalarT240.Terminal37TripleFutureActual

namespace W20ScalarT240.Terminal25ZeroZeroFourthFuture
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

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

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (j : Fin 5) (a b c d e : Fin 2) : Prop where
  prior : ∃ i : Fin 4, ∃ A B C D E : Fin 2,
    Terminal25ZeroZeroFuture.ActualProfile rows base i A B C D E
  late : ∃ u : Fin 2, ∃ x : Fin 19, ∃ B C D v w : Fin 2,
    Terminal37TripleFuture.ActualProfile rows base u x e B C D v w ∧ u.val=0
  jval : 9+j.val=(rows.getD (base+33) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4
  bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 4
  ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4
  dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 4
  ecut : e.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3
  q33 : (rows.getD (base+33) []).take 4=[10,3,6,9+j.val]
  q34 : (rows.getD (base+34) []).take 4=row34 j a
  q35 : (rows.getD (base+35) []).take 4=row35 j a b
  q36 : (rows.getD (base+36) []).take 4=row36 j a b c
  q37 : (rows.getD (base+37) []).take 3=row37 j a b c d
  refined : Refined (9+j.val) a.val c.val e.val
    ((rows.getD (base+34) []).take 4) ((rows.getD (base+35) []).take 4)
    ((rows.getD (base+36) []).take 4) ((rows.getD (base+37) []).take 3)
  source29 :
    ((rows.getD (base+29) []).getD 4 0=6 ∧
      highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0) ∨
    ((rows.getD (base+29) []).getD 4 0=8 ∧
      highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=1)
  cut27zero : highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0
  correlation : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=
    highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6

theorem caps_phase25_zero_zero_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0]) :
    ∃ j : Fin 5, ∃ a b c d e : Fin 2, ActualProfile rows base j a b c d e := by
  have hw4 : 4≤width := by omega
  obtain ⟨i,A,B,C,D,E,prior⟩ :=
    Terminal25ZeroZeroFuture.caps_phase25_zero_zero_future_profile
      width rows hc base hb hw6 entry
  let z := (Terminal25ZeroZeroFuture.row33 i A B C D).getD 3 0
  have zb : 9≤z ∧ z≤13 := source_bounds _ _ _ _ prior.selected
  let j : Fin 5 := ⟨z-9,by omega⟩
  have jz : 9+j.val=z := by dsimp [j]; omega
  have value33 : (rows.getD (base+33) []).getD 3 0=z :=
    take_value _ _ 4 3 (by decide) prior.q33
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc _ (by omega))
  have q33 : (rows.getD (base+33) []).take 4=[10,3,6,9+j.val] := by
    rw [take_succ_getD _ 3 (by rw [ports33.1]; omega),prior.third33,value33,←jz]
    rfl
  obtain ⟨u33,v33,x33,a33,b33,c33,d33,h33,old33,u0,v1⟩ := prior.late
  have x6 : x33.val=6 := old33.xval.trans
    (take_value _ _ 3 2 (by decide) prior.third33)
  have a1 : a33.val=1 := old33.acut.trans prior.cut33three
  have oldTail : Terminal33TripleFuture.TailProfile 0 1 6 1 c33.val h33.val
      ((rows.getD (base+35) []).take 3) ((rows.getD (base+36) []).take 3)
      ((rows.getD (base+37) []).take 2) := by
    simpa only [u0,v1,x6,a1] using old33.reduced.2.2
  have tail := tail33_ports _ _ _ _ _ oldTail
  have cut35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 3=1 :=
    old33.ccut.symm.trans tail.1
  have cut37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 2=0 :=
    old33.hcut.symm.trans tail.2.1
  obtain ⟨u37,x37,e,b37,c37,d37,v37,w37,late⟩ :=
    Terminal37TripleFuture.caps_phase37_triple_profile width rows hc base hb
  have u37zero : u37.val=0 := late.ucut.trans cut37
  have oldLate : Terminal37TripleFuture.Profile 0 x37.val e.val b37.val c37.val
      v37.val w37.val ((rows.getD (base+38) []).take 3)
      ((rows.getD (base+39) []).take 3) ((rows.getD (base+40) []).take 3)
      ((rows.getD (base+41) []).take 2) := by
    simpa only [u37zero] using late.reduced
  have latePort := late37_ports _ _ _ _ _ _ _ _ _ _ oldLate
  obtain ⟨a,acut,out33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 4 (by decide) hw4 4 (by decide)
  have q34 : (rows.getD (base+34) []).take 4=row34 j a := by
    change (rows.getD (base+34) []).take 4=
      (step 33 ((rows.getD (base+33) []).take 4) a.val).take 4 at out33
    simpa only [q33,row34] using out33
  obtain ⟨b,bcut,out34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 4 (by decide) hw4 4 (by decide)
  have q35 : (rows.getD (base+35) []).take 4=row35 j a b := by
    change (rows.getD (base+35) []).take 4=
      (step 34 ((rows.getD (base+34) []).take 4) b.val).take 4 at out34
    simpa only [q34,row35] using out34
  obtain ⟨c,ccut,out35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 4 (by decide) hw4 4 (by decide)
  have q36 : (rows.getD (base+36) []).take 4=row36 j a b c := by
    change (rows.getD (base+36) []).take 4=
      (step 35 ((rows.getD (base+35) []).take 4) c.val).take 4 at out35
    simpa only [q35,row36] using out35
  obtain ⟨d,dcut,out36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 4 (by decide) hw4 3 (by decide)
  have q37 : (rows.getD (base+37) []).take 3=row37 j a b c d := by
    change (rows.getD (base+37) []).take 3=
      (step 36 ((rows.getD (base+36) []).take 4) d.val).take 3 at out36
    simpa only [q36,row37] using out36
  have rec33 := actual_cut width rows hc (base+33) (by omega) 3 hw4 _ q33 a acut
  have gate33 : (9+j.val+a.val)/10=1 := rec33.symm.trans prior.cut33three
  have rec35 := actual_cut width rows hc (base+35) (by omega) 3 hw4 _ q35 c ccut
  have gate35 : ((row35 j a b).getD 3 0+c.val)/10=1 := rec35.symm.trans cut35
  have small35 : (row35 j a b).take 3=[6,8,11] := by
    rw [←q35,List.take_take]
    exact tail.2.2.1
  have small36 : (row36 j a b c).take 3=[13,17,3] := by
    rw [←q36,List.take_take]
    exact tail.2.2.2.1
  have small37 : (row37 j a b c d).take 2=[12,11] := by
    rw [←q37,List.take_take]
    exact tail.2.2.2.2
  have value37 := take_value _ _ 3 2 (by decide) q37
  have gate37 : ThirdPort ((row37 j a b c d).getD 2 0) e.val := by
    simpa only [late.xval,value37] using latePort
  have checked := certificate j a b c d e gate33 gate35 small35 small36 small37 gate37
  have refined : Refined (9+j.val) a.val c.val e.val
      ((rows.getD (base+34) []).take 4) ((rows.getD (base+35) []).take 4)
      ((rows.getD (base+36) []).take 4) ((rows.getD (base+37) []).take 3) := by
    simpa only [q34,q35,q36,q37] using checked
  have sameCut : E.val=a.val := prior.ecut.trans acut.symm
  have oldSelected : Terminal25ZeroZeroFuture.Selected (6+i.val) A.val (9+j.val) a.val := by
    rw [jz]
    simpa only [sameCut] using prior.selected
  have source := source_refined _ _ _ _ _ _ _ _ _ _ oldSelected checked
  obtain ⟨x25,a25,b26,c27,d28,earlier,x25zero⟩ := prior.prior
  have inlet : i.val=2*a25.val+c27.val := by
    simpa only [←earlier.acut,←earlier.ccut] using prior.inlet
  have ab := a25.isLt
  have cb := c27.isLt
  have czero : c27.val=0 := by
    rcases source with s | s <;> omega
  have correlation : A.val=a25.val := by
    rcases source with s | s <;> omega
  have source29 :
      ((rows.getD (base+29) []).getD 4 0=6 ∧
        highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0) ∨
      ((rows.getD (base+29) []).getD 4 0=8 ∧
        highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=1) := by
    simpa only [prior.ival,prior.acut] using source
  exact ⟨j,a,b,c,d,e,{
    prior := ⟨i,A,B,C,D,E,prior⟩
    late := ⟨u37,x37,b37,c37,d37,v37,w37,late,u37zero⟩
    jval := jz.trans value33.symm
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := late.acut
    q33 := q33
    q34 := q34
    q35 := q35
    q36 := q36
    q37 := q37
    refined := refined
    source29 := source29
    cut27zero := earlier.ccut.symm.trans czero
    correlation := prior.acut.symm.trans (correlation.trans earlier.acut) }⟩

theorem caps_phase25_zero_zero_fourth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0]) :
    (rows.getD (base+29) []).getD 4 0∈[6,8] ∧
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6=0 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6 ∧
    (rows.getD (base+33) []).getD 3 0∈[12,13] ∧
    ((rows.getD (base+37) []).take 3=[12,11,3] ∨
      (rows.getD (base+37) []).take 3=[12,11,4]) := by
  obtain ⟨j,a,b,c,d,e,p⟩ := caps_phase25_zero_zero_fourth_profile width rows hc base hb hw6 entry
  have source : (rows.getD (base+29) []).getD 4 0∈[6,8] := by
    rcases p.source29 with h | h <;> simp only [h.1,List.mem_cons,List.mem_singleton] <;> simp
  refine ⟨source,p.cut27zero,p.correlation,?_⟩
  rcases p.refined with h | h
  · refine ⟨?_,Or.inl h.2.2.2.2.2.2.2⟩
    rw [←p.jval,h.1]
    simp
  · refine ⟨?_,Or.inr h.2.2.2.2.2.2.2⟩
    rw [←p.jval,h.1]
    simp

#print axioms caps_phase25_zero_zero_fourth_profile
#print axioms caps_phase25_zero_zero_fourth_ports
end W20ScalarT240.Terminal25ZeroZeroFourthFuture
