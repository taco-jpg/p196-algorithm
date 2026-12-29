import P196.W20ScalarT240.Terminal41HighFourthFutureAlgebra
import P196.W20ScalarT240.Terminal33HighFortyFiveReusedActual

namespace W20ScalarT240.Terminal41HighFourthFuture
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
    (z : Fin 19) (a b c d : Fin 2) : Prop where
  prior : Terminal33HighFortyFiveReused.ActualProfile rows base
  zval : z.val=(rows.getD (base+41) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 4
  bcut : b.val=highCarryAt (rows.getD (base+42) []) (scalarCarry (base+42)) 4
  ccut : c.val=highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 4
  dcut : d.val=highCarryAt (rows.getD (base+44) []) (scalarCarry (base+44)) 4
  q41 : (rows.getD (base+41) []).take 4=[2,4,5,z.val]
  q42 : (rows.getD (base+42) []).take 4=row42 z a
  q43 : (rows.getD (base+43) []).take 4=row43 z a b
  q44 : (rows.getD (base+44) []).take 4=row44 z a b c
  q45 : (rows.getD (base+45) []).take 3=row45 z a b c d
  gate41 : (z.val+a.val)/10=1
  gate43 : ((row43 z a b).getD 3 0+c.val)/10=0
  selected : Port z.val a.val c.val ((row43 z a b).getD 3 0)
    ((row45 z a b c d).getD 2 0)

theorem caps_phase33_high41_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    ∃ z : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base z a b c d := by
  have prior := Terminal33HighFortyFiveReused.caps_phase33_high_forty_five_profile
    width rows hc base hb entry
  have hw4 : 4≤width := caps_width_four width rows hc
  have ports41 := edge_ports width (base+41) _ _
    (actual_edge width rows hc _ (by omega))
  let z := (rows.getD (base+41) []).getD 3 0
  have q41raw : (rows.getD (base+41) []).take 4=[2,4,5,z] := by
    rw [take_succ_getD _ 3 (by rw [ports41.1]; omega),prior.q41]
    rfl
  have zb : z≤18 := ports41.2.2.1 z (List.mem_of_mem_take (by rw [q41raw]; simp))
  let Z : Fin 19 := ⟨z,Nat.lt_succ_of_le zb⟩
  have q41 : (rows.getD (base+41) []).take 4=[2,4,5,Z.val] := q41raw
  obtain ⟨a,acut,out41⟩ := caps_forward_prefix width rows hc base hb
    41 (by decide) 4 (by decide) hw4 4 (by decide)
  have q42 : (rows.getD (base+42) []).take 4=row42 Z a := by
    change (rows.getD (base+42) []).take 4=
      (step 41 ((rows.getD (base+41) []).take 4) a.val).take 4 at out41
    simpa only [q41,row42] using out41
  obtain ⟨b,bcut,out42⟩ := caps_forward_prefix width rows hc base hb
    42 (by decide) 4 (by decide) hw4 4 (by decide)
  have q43 : (rows.getD (base+43) []).take 4=row43 Z a b := by
    change (rows.getD (base+43) []).take 4=
      (step 42 ((rows.getD (base+42) []).take 4) b.val).take 4 at out42
    simpa only [q42,row43] using out42
  obtain ⟨c,ccut,out43⟩ := caps_forward_prefix width rows hc base hb
    43 (by decide) 4 (by decide) hw4 4 (by decide)
  have q44 : (rows.getD (base+44) []).take 4=row44 Z a b c := by
    change (rows.getD (base+44) []).take 4=
      (step 43 ((rows.getD (base+43) []).take 4) c.val).take 4 at out43
    simpa only [q43,row44] using out43
  obtain ⟨d,dcut,out44⟩ := caps_forward_prefix width rows hc base hb
    44 (by decide) 4 (by decide) hw4 3 (by decide)
  have q45 : (rows.getD (base+45) []).take 3=row45 Z a b c d := by
    change (rows.getD (base+45) []).take 3=
      (step 44 ((rows.getD (base+44) []).take 4) d.val).take 3 at out44
    simpa only [q44,row45] using out44
  have rec41 := actual_cut width rows hc (base+41) (by omega) 3 hw4 _ q41 a acut
  have gate41 : (Z.val+a.val)/10=1 := rec41.symm.trans prior.cut41_three
  have rec43 := actual_cut width rows hc (base+43) (by omega) 3 hw4 _ q43 c ccut
  have gate43 : ((row43 Z a b).getD 3 0+c.val)/10=0 :=
    rec43.symm.trans prior.cut43_three
  have coarse42 : (row42 Z a).take 3=[4,8,11] := by
    rw [←q42,List.take_take]
    exact prior.q42
  have coarse43 : (row43 Z a b).take 3=[11,12,10] := by
    rw [←q43,List.take_take]
    exact prior.q43
  have coarse44 : (row44 Z a b c).take 3=[3,6,1] := by
    rw [←q44,List.take_take]
    exact prior.q44
  have coarse45 : (row45 Z a b c d).take 2=[9,7] := by
    rw [←q45,List.take_take]
    exact prior.q45
  have value45 := take_value _ _ 3 2 (by decide) q45
  have future45 : (row45 Z a b c d).getD 2 0∈[2,3,4,6,7] := by
    rw [←value45]
    exact prior.third45
  have selected := certificate Z a b c d gate41 gate43
    coarse42 coarse43 coarse44 coarse45 future45
  exact ⟨Z,a,b,c,d,{
    prior := prior, zval := rfl,
    acut := acut, bcut := bcut, ccut := ccut, dcut := dcut,
    q41 := q41, q42 := q42, q43 := q43, q44 := q44, q45 := q45,
    gate41 := gate41, gate43 := gate43, selected := selected }⟩

theorem caps_phase33_high41_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    (rows.getD (base+41) []).getD 3 0∈[9,10,11,12,14,15,16,17] := by
  obtain ⟨z,a,b,c,d,p⟩ := caps_phase33_high41_profile width rows hc base hb entry
  have values := source_values _ _ _ _ _ p.selected
  simpa only [p.zval] using values

#print axioms caps_phase33_high41_profile
#print axioms caps_phase33_high41_values
end W20ScalarT240.Terminal41HighFourthFuture
