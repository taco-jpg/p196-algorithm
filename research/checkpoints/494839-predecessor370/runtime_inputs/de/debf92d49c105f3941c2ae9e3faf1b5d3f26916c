import P196.W20ScalarT240.Terminal29ZeroSixthFutureAlgebra
import P196.W20ScalarT240.Terminal25ZeroZeroFourthFutureActual

namespace W20ScalarT240.Terminal29ZeroSixthFuture
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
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
    (A : Fin 2) (y : Fin 19) (a b c d e : Fin 2) : Prop where
  prior : ∃ j : Fin 5, ∃ a33 b34 c35 d36 e37 : Fin 2,
    Terminal25ZeroZeroFourthFuture.ActualProfile rows base j a33 b34 c35 d36 e37
  Acut : A.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6
  cut29five : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=A.val
  yval : y.val=(rows.getD (base+29) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6
  bcut : b.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6
  ccut : c.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6
  dcut : d.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 6
  ecut : e.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5
  q29 : (rows.getD (base+29) []).take 6=[17,11,12,14,6+2*A.val,y.val]
  q30 : (rows.getD (base+30) []).take 6=row30 A y a
  q31 : (rows.getD (base+31) []).take 6=row31 A y a b
  q32 : (rows.getD (base+32) []).take 6=row32 A y a b c
  q33 : (rows.getD (base+33) []).take 5=row33 A y a b c d
  input : InputPort A.val y.val a.val
  fifth : FifthProfile A.val ((rows.getD (base+33) []).getD 3 0)
    ((rows.getD (base+33) []).getD 4 0)

theorem caps_phase25_zero_zero_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0]) :
    ∃ A : Fin 2, ∃ y : Fin 19, ∃ a b c d e : Fin 2,
      ActualProfile rows base A y a b c d e := by
  have hw5 : 5≤width := by omega
  obtain ⟨j,a33,b34,c35,d36,e37,prior⟩ :=
    Terminal25ZeroZeroFourthFuture.caps_phase25_zero_zero_fourth_profile
      width rows hc base hb hw6 entry
  obtain ⟨i,Aold,Bold,Cold,Dold,Eold,old⟩ := prior.prior
  obtain ⟨A,Acut,_⟩ := caps_forward_prefix width rows hc base hb
    25 (by decide) 6 (by decide) hw6 6 (by decide)
  have cut29A : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=A.val :=
    prior.correlation.trans Acut.symm
  have ieq : i.val=2*A.val := by
    have value := old.ival
    rcases prior.source29 with ⟨v6,h0⟩ | ⟨v8,h1⟩
    · have Azero := cut29A.symm.trans h0
      omega
    · have Aone := cut29A.symm.trans h1
      omega
  have q29five : (rows.getD (base+29) []).take 5=[17,11,12,14,6+2*A.val] := by
    simpa only [ieq] using old.q29
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc _ (by omega))
  let y := (rows.getD (base+29) []).getD 5 0
  have q29raw : (rows.getD (base+29) []).take 6=[17,11,12,14,6+2*A.val,y] := by
    rw [take_succ_getD _ 5 (by rw [ports29.1]; omega),q29five]
    rfl
  have yb : y≤18 := ports29.2.2.1 y (List.mem_of_mem_take (by rw [q29raw]; simp))
  let Y : Fin 19 := ⟨y,by omega⟩
  have q29 : (rows.getD (base+29) []).take 6=[17,11,12,14,6+2*A.val,Y.val] := q29raw
  obtain ⟨a,acut,out29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 6 (by decide) hw6 6 (by decide)
  have q30 : (rows.getD (base+30) []).take 6=row30 A Y a := by
    change (rows.getD (base+30) []).take 6=
      (step 29 ((rows.getD (base+29) []).take 6) a.val).take 6 at out29
    simpa only [q29,row30] using out29
  obtain ⟨b,bcut,out30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 6 (by decide) hw6 6 (by decide)
  have q31 : (rows.getD (base+31) []).take 6=row31 A Y a b := by
    change (rows.getD (base+31) []).take 6=
      (step 30 ((rows.getD (base+30) []).take 6) b.val).take 6 at out30
    simpa only [q30,row31] using out30
  obtain ⟨c,ccut,out31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 6 (by decide) hw6 6 (by decide)
  have q32 : (rows.getD (base+32) []).take 6=row32 A Y a b c := by
    change (rows.getD (base+32) []).take 6=
      (step 31 ((rows.getD (base+31) []).take 6) c.val).take 6 at out31
    simpa only [q31,row32] using out31
  obtain ⟨d,dcut,out32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 6 (by decide) hw6 5 (by decide)
  have q33 : (rows.getD (base+33) []).take 5=row33 A Y a b c d := by
    change (rows.getD (base+33) []).take 5=
      (step 32 ((rows.getD (base+32) []).take 6) d.val).take 5 at out32
    simpa only [q32,row33] using out32
  obtain ⟨e,ecut,_⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 5 (by decide) hw5 5 (by decide)
  have rec29 := actual_cut width rows hc (base+29) (by omega) 5 hw6 _ q29 a acut
  have gate29 : (Y.val+a.val)/10=A.val := rec29.symm.trans cut29A
  have rec315 := actual_cut width rows hc (base+31) (by omega) 5 hw6 _ q31 c ccut
  have ports31 := edge_ports width (base+31) _ _
    (actual_edge width rows hc _ (by omega))
  have rec314 := highCarryAt_eq (rows.getD (base+31) []) (scalarCarry (base+31)) 4
    (by rw [ports31.1]; omega)
  rw [take_value _ _ 6 4 (by decide) q31,rec315] at rec314
  have rec313 := highCarryAt_eq (rows.getD (base+31) []) (scalarCarry (base+31)) 3
    (by rw [ports31.1]; omega)
  rw [take_value _ _ 6 3 (by decide) q31,rec314] at rec313
  have gate31 : ((row31 A Y a b).getD 3 0+
      ((row31 A Y a b).getD 4 0+((row31 A Y a b).getD 5 0+c.val)/10)/10)/10=1 :=
    rec313.symm.trans (Terminal29TripleFuture.caps_phase31_cut3_one width rows hc base hb)
  have third33 : (row33 A Y a b c d).take 3=[10,3,6] := by
    rw [←q33,List.take_take]
    exact old.third33
  have rec33 := actual_cut width rows hc (base+33) (by omega) 4 hw5 _ q33 e ecut
  have value33three := take_value _ _ 5 3 (by decide) q33
  have value33four := take_value _ _ 5 4 (by decide) q33
  have fourth33 : (row33 A Y a b c d).getD 3 0=9+j.val :=
    value33three.symm.trans prior.jval.symm
  have gate33 :
      ((row33 A Y a b c d).getD 3 0=12 ∧
        ((row33 A Y a b c d).getD 4 0+e.val)/10=1) ∨
      ((row33 A Y a b c d).getD 3 0=13 ∧
        ((row33 A Y a b c d).getD 4 0+e.val)/10=0) := by
    rcases prior.refined with h | h
    · exact Or.inl ⟨fourth33.trans h.1,rec33.symm.trans (prior.acut.symm.trans h.2.1)⟩
    · exact Or.inr ⟨fourth33.trans h.1,rec33.symm.trans (prior.acut.symm.trans h.2.1)⟩
  have checked := certificate A Y a b c d e gate29 gate31 third33 gate33
  have fifth : FifthProfile A.val ((rows.getD (base+33) []).getD 3 0)
      ((rows.getD (base+33) []).getD 4 0) := by
    simpa only [←value33three,←value33four] using checked.2
  exact ⟨A,Y,a,b,c,d,e,{
    prior := ⟨j,a33,b34,c35,d36,e37,prior⟩
    Acut := Acut
    cut29five := cut29A
    yval := rfl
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
    input := checked.1
    fifth := fifth }⟩

theorem caps_phase25_zero_zero_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,0,0]) :
    (highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=0 ∧
      (rows.getD (base+29) []).getD 5 0∈[2,3,4,7,8,9]) ∨
    (highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 6=1 ∧
      (rows.getD (base+29) []).getD 5 0∈[9,10,12,14,15,17]) := by
  obtain ⟨A,y,a,b,c,d,e,p⟩ := caps_phase25_zero_zero_sixth_profile width rows hc base hb hw6 entry
  have values := source_values _ _ _ p.input
  simpa only [p.Acut,p.yval] using values

#print axioms caps_phase25_zero_zero_sixth_profile
#print axioms caps_phase25_zero_zero_sixth_values
end W20ScalarT240.Terminal29ZeroSixthFuture
