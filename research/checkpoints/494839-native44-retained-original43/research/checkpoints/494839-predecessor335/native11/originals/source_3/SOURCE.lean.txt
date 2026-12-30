import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.Terminal33TwoElevenFifthAlgebra
import P196.W20ScalarT240.Terminal33TwoElevenFutureActual

namespace W20ScalarT240.Terminal33TwoElevenFifth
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
    (w : Fin 19) (a b c d e : Fin 2) : Prop where
  prior : ∃ A B C D k : Fin 2,
    Terminal33TwoElevenFuture.ActualProfile rows base A B C D k
  wval : w.val=(rows.getD (base+33) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5
  bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 5
  ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5
  dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 5
  ecut : e.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4
  q33 : (rows.getD (base+33) []).take 5=[10,1,2,11,w.val]
  q34 : (rows.getD (base+34) []).take 5=row34 w a
  q35 : (rows.getD (base+35) []).take 5=row35 w a b
  q36 : (rows.getD (base+36) []).take 5=row36 w a b c
  q37 : (rows.getD (base+37) []).take 4=row37 w a b c d
  selected : Selected w.val a.val ((row37 w a b c d).getD 3 0) e.val

theorem caps_phase33_two_eleven_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    ∃ w : Fin 19, ∃ a b c d e : Fin 2, ActualProfile rows base w a b c d e := by
  have hw5 := caps_width_five width rows hc
  have hw4 : 4≤width := by omega
  obtain ⟨A,B,C,D,k,prior⟩ :=
    Terminal33TwoElevenFuture.caps_phase33_two_eleven_future width rows hc base hb entry
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc _ (by omega))
  let w0 := (rows.getD (base+33) []).getD 4 0
  have raw33 : (rows.getD (base+33) []).take 5=[10,1,2,11,w0] := by
    calc
      _ = (rows.getD (base+33) []).take 4 ++ [w0] :=
        take_succ_getD _ 4 (by rw [ports33.1]; omega)
      _ = [10,1,2,11,w0] := by rw [entry]; rfl
  have wb : w0≤18 := ports33.2.2.1 w0
    (List.mem_of_mem_take (by rw [raw33]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q33 : (rows.getD (base+33) []).take 5=[10,1,2,11,w.val] := raw33
  obtain ⟨a,acut,out33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 5 (by decide) hw5 5 (by decide)
  have q34 : (rows.getD (base+34) []).take 5=row34 w a := by
    change (rows.getD (base+34) []).take 5=
      (step 33 ((rows.getD (base+33) []).take 5) a.val).take 5 at out33
    simpa only [q33,row34] using out33
  obtain ⟨b,bcut,out34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 5 (by decide) hw5 5 (by decide)
  have q35 : (rows.getD (base+35) []).take 5=row35 w a b := by
    change (rows.getD (base+35) []).take 5=
      (step 34 ((rows.getD (base+34) []).take 5) b.val).take 5 at out34
    simpa only [q34,row35] using out34
  obtain ⟨c,ccut,out35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 5 (by decide) hw5 5 (by decide)
  have q36 : (rows.getD (base+36) []).take 5=row36 w a b c := by
    change (rows.getD (base+36) []).take 5=
      (step 35 ((rows.getD (base+35) []).take 5) c.val).take 5 at out35
    simpa only [q35,row36] using out35
  obtain ⟨d,dcut,out36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 5 (by decide) hw5 4 (by decide)
  have q37 : (rows.getD (base+37) []).take 4=row37 w a b c d := by
    change (rows.getD (base+37) []).take 4=
      (step 36 ((rows.getD (base+36) []).take 5) d.val).take 4 at out36
    simpa only [q36,row37] using out36
  obtain ⟨e,ecut,_⟩ := caps_forward_prefix width rows hc base hb
    37 (by decide) 4 (by decide) hw4 4 (by decide)
  have rec33 := actual_cut width rows hc (base+33) (by omega) 4 hw5 _ q33 a acut
  have first : (w.val+a.val)/10=0 :=
    rec33.symm.trans (prior.transport.acut.symm.trans prior.azero)
  have rec35 := actual_cut width rows hc (base+35) (by omega) 4 hw5 _ q35 c ccut
  have third : ((row35 w a b).getD 4 0+c.val)/10=1 :=
    rec35.symm.trans (prior.transport.ccut.symm.trans prior.cone)
  have rec37 := actual_cut width rows hc (base+37) (by omega) 3 hw4 _ q37 e ecut
  have bridge : ((row37 w a b c d).getD 3 0+e.val)/10=1 :=
    rec37.symm.trans prior.late.cut37
  have cropped : (rows.getD (base+37) []).take 3=(row37 w a b c d).take 3 := by
    have q := congrArg (List.take 3) q37
    simpa only [List.take_take,Nat.min_eq_left (by decide : 3≤4)] using q
  have future : (row37 w a b c d).take 3=[12,15,13] :=
    cropped.symm.trans prior.q37
  exact ⟨w,a,b,c,d,e,{
    prior := ⟨A,B,C,D,k,prior⟩
    wval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    q33 := q33
    q34 := q34
    q35 := q35
    q36 := q36
    q37 := q37
    selected := certificate w a b c d e first third bridge future }⟩

theorem caps_phase33_two_eleven_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    (rows.getD (base+33) []).getD 4 0∈[4,8,9] := by
  obtain ⟨w,a,b,c,d,e,p⟩ := caps_phase33_two_eleven_fifth_profile width rows hc base hb entry
  have selected := source_values _ _ _ _ p.selected
  simpa only [p.wval] using selected

theorem caps_phase33_two_eleven_fifth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    Selected ((rows.getD (base+33) []).getD 4 0)
      (highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5)
      ((rows.getD (base+37) []).getD 3 0)
      (highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4) := by
  obtain ⟨w,a,b,c,d,e,p⟩ := caps_phase33_two_eleven_fifth_profile width rows hc base hb entry
  have fourth := take_value _ _ 4 3 (by decide) p.q37
  simpa only [p.wval,p.acut,p.ecut,←fourth] using p.selected

#print axioms caps_phase33_two_eleven_fifth_profile
#print axioms caps_phase33_two_eleven_fifth_values
#print axioms caps_phase33_two_eleven_fifth_ports
end W20ScalarT240.Terminal33TwoElevenFifth
