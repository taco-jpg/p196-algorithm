import P196.W20ScalarT240.Terminal25ZeroZeroFutureAlgebra
import P196.W20ScalarT240.Terminal25ZeroSixthActual
import P196.W20ScalarT240.Terminal33TripleFutureActual

namespace W20ScalarT240.Terminal25ZeroZeroFuture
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
    (i : Fin 4) (a b c d e : Fin 2) : Prop where
  prior : ∃ x : Fin 19, ∃ A B C D : Fin 2,
    Terminal25ZeroSixth.ReturnProfile rows base x A B C D ∧ x.val=0
  late : ∃ u v : Fin 2, ∃ z : Fin 19, ∃ A B C D h : Fin 2,
    Terminal33TripleFuture.ActualProfile rows base u v z A B C D h ∧
      u.val=0 ∧ v.val=1
  ival : 6+i.val=(rows.getD (base+29) []).getD 4 0
  inlet : i.val=
    2*highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6+
      highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 6
  acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5
  bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5
  ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 5
  dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 5
  ecut : e.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4
  q29 : (rows.getD (base+29) []).take 5=[17,11,12,14,6+i.val]
  q30 : (rows.getD (base+30) []).take 5=row30 i a
  q31 : (rows.getD (base+31) []).take 5=row31 i a b
  q32 : (rows.getD (base+32) []).take 5=row32 i a b c
  q33 : (rows.getD (base+33) []).take 4=row33 i a b c d
  third33 : (rows.getD (base+33) []).take 3=[10,3,6]
  cut33three : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=1
  selected : Selected (6+i.val) a.val ((row33 i a b c d).getD 3 0) e.val

theorem caps_phase25_zero_zero_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0]) :
    ∃ i : Fin 4, ∃ a b c d e : Fin 2, ActualProfile rows base i a b c d e := by
  have hw5 : 5≤width := by omega
  have hw4 : 4≤width := by omega
  have prefix25 : (rows.getD (base+25) []).take 5=[8,12,10,1,0] := by
    have crop := congrArg (List.take 5) entry
    simpa only [List.take_take] using crop
  have zero25 : (rows.getD (base+25) []).getD 5 0=0 :=
    take_value _ _ 6 5 (by decide) entry
  obtain ⟨x,A,B,C,D,prior⟩ :=
    Terminal25ZeroSixth.caps_phase25_zero_sixth_return_profile
      width rows hc base hb hw6 prefix25 (Or.inl zero25)
  have xzero : x.val=0 := prior.xval.trans zero25
  have oldReturn := Terminal25ZeroSixth.zero_return _ _ _ _ _ _ _ _ _ prior.selected xzero
  have ib : 2*A.val+C.val<4 := by
    have aa := A.isLt
    have cc := C.isLt
    omega
  let i : Fin 4 := ⟨2*A.val+C.val,ib⟩
  have q29 : (rows.getD (base+29) []).take 5=[17,11,12,14,6+i.val] := by
    simpa only [i,Nat.add_assoc] using oldReturn.1
  obtain ⟨u,v,z,aa,bb,cc,dd,h,late⟩ :=
    Terminal33TripleFuture.caps_phase33_triple_profile width rows hc base hb
  have uzero : u.val=0 := late.ucut.trans prior.prior.cut33
  have vone : v.val=1 := late.vcut.trans prior.prior.cut35
  have tail : Terminal33TripleFuture.TailProfile 0 1 z.val aa.val cc.val h.val
      ((rows.getD (base+35) []).take 3) ((rows.getD (base+36) []).take 3)
      ((rows.getD (base+37) []).take 2) := by
    simpa only [uzero,vone] using late.reduced.2.2
  have latePair := late_ports _ _ _ _ _ _ _ tail
  obtain ⟨a,acut,out29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 5 (by decide) hw5 5 (by decide)
  have q30 : (rows.getD (base+30) []).take 5=row30 i a := by
    change (rows.getD (base+30) []).take 5=
      (step 29 ((rows.getD (base+29) []).take 5) a.val).take 5 at out29
    simpa only [q29,row30] using out29
  obtain ⟨b,bcut,out30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 5 (by decide) hw5 5 (by decide)
  have q31 : (rows.getD (base+31) []).take 5=row31 i a b := by
    change (rows.getD (base+31) []).take 5=
      (step 30 ((rows.getD (base+30) []).take 5) b.val).take 5 at out30
    simpa only [q30,row31] using out30
  obtain ⟨c,ccut,out31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 5 (by decide) hw5 5 (by decide)
  have q32 : (rows.getD (base+32) []).take 5=row32 i a b c := by
    change (rows.getD (base+32) []).take 5=
      (step 31 ((rows.getD (base+31) []).take 5) c.val).take 5 at out31
    simpa only [q31,row32] using out31
  obtain ⟨d,dcut,out32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 5 (by decide) hw5 4 (by decide)
  have q33 : (rows.getD (base+33) []).take 4=row33 i a b c d := by
    change (rows.getD (base+33) []).take 4=
      (step 32 ((rows.getD (base+32) []).take 5) d.val).take 4 at out32
    simpa only [q32,row33] using out32
  obtain ⟨e,ecut,_⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 4 (by decide) hw4 4 (by decide)
  have rec31five := actual_cut width rows hc (base+31) (by omega) 4 hw5 _ q31 c ccut
  have ports31 := edge_ports width (base+31) _ _
    (actual_edge width rows hc _ (by omega))
  have rec31 := highCarryAt_eq (rows.getD (base+31) []) (scalarCarry (base+31)) 3
    (by rw [ports31.1]; omega)
  rw [take_value _ _ 5 3 (by decide) q31,rec31five] at rec31
  have gate31 : ((row31 i a b).getD 3 0+((row31 i a b).getD 4 0+c.val)/10)/10=1 :=
    rec31.symm.trans (Terminal29TripleFuture.caps_phase31_cut3_one width rows hc base hb)
  have rec33 := actual_cut width rows hc (base+33) (by omega) 3 hw4 _ q33 e ecut
  have v33 := take_value _ _ 4 2 (by decide) q33
  have gateLate : LatePair ((row33 i a b c d).getD 2 0)
      (((row33 i a b c d).getD 3 0+e.val)/10) := by
    simpa only [late.xval,late.acut,v33,rec33] using latePair
  have crop2 : (rows.getD (base+33) []).take 2=(row33 i a b c d).take 2 := by
    have crop := congrArg (List.take 2) q33
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤4)] using crop
  have pair33 : (row33 i a b c d).take 2=[10,3] := crop2.symm.trans prior.prior.q33
  have checked := certificate i a b c d e gate31 pair33 gateLate
  have crop3 : (rows.getD (base+33) []).take 3=(row33 i a b c d).take 3 := by
    have crop := congrArg (List.take 3) q33
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)] using crop
  exact ⟨i,a,b,c,d,e,{
    prior := ⟨x,A,B,C,D,prior,xzero⟩
    late := ⟨u,v,z,aa,bb,cc,dd,h,late,uzero,vone⟩
    ival := (take_value _ _ 5 4 (by decide) q29).symm
    inlet := by
      change 2*A.val+C.val=_
      rw [prior.acut,prior.ccut]
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    q29 := q29
    q30 := q30
    q31 := q31
    q32 := q32
    q33 := q33
    third33 := crop3.trans checked.1
    cut33three := rec33.trans checked.2.1
    selected := checked.2.2 }⟩

theorem caps_phase25_zero_zero_future_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0]) :
    (rows.getD (base+29) []).getD 4 0∈[6,7,8] ∧
    (rows.getD (base+33) []).take 3=[10,3,6] ∧
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 3=1 := by
  obtain ⟨i,a,b,c,d,e,p⟩ := caps_phase25_zero_zero_future_profile width rows hc base hb hw6 entry
  have values := source_values _ _ _ _ p.selected
  refine ⟨?_,p.third33,p.cut33three⟩
  simpa only [p.ival] using values

theorem caps_phase25_zero_zero_seven_bridge
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0])
    (seven : (rows.getD (base+29) []).getD 4 0=7) :
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=1 ∧
    (rows.getD (base+33) []).getD 3 0=9 ∧
    highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=1 := by
  obtain ⟨i,a,b,c,d,e,p⟩ := caps_phase25_zero_zero_future_profile width rows hc base hb hw6 entry
  obtain ⟨ao,z9,eo⟩ := seven_bridge _ _ _ _ p.selected (p.ival.trans seven)
  exact ⟨p.acut.symm.trans ao,(take_value _ _ 4 3 (by decide) p.q33).trans z9,
    p.ecut.symm.trans eo⟩

#print axioms caps_phase25_zero_zero_future_profile
#print axioms caps_phase25_zero_zero_future_values
#print axioms caps_phase25_zero_zero_seven_bridge
end W20ScalarT240.Terminal25ZeroZeroFuture
