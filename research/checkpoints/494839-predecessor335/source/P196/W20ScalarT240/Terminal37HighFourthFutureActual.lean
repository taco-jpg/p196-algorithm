import P196.W20ScalarT240.Terminal37HighFourthFutureAlgebra
import P196.W20ScalarT240.Terminal33TwoElevenFifthActual

namespace W20ScalarT240.Terminal37HighFourthFuture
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
    (z : Fin 19) (a b c d e k : Fin 2) : Prop where
  prior : ∃ w : Fin 19, ∃ A B C D E : Fin 2,
    Terminal33TwoElevenFifth.ActualProfile rows base w A B C D E
  late : Terminal33TwoElevenFuture.LateProfile rows base k
  zval : z.val=(rows.getD (base+37) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 4
  bcut : b.val=highCarryAt (rows.getD (base+38) []) (scalarCarry (base+38)) 4
  ccut : c.val=highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 4
  dcut : d.val=highCarryAt (rows.getD (base+40) []) (scalarCarry (base+40)) 4
  ecut : e.val=highCarryAt (rows.getD (base+41) []) (scalarCarry (base+41)) 3
  q37 : (rows.getD (base+37) []).take 4=[12,15,13,z.val]
  q38 : (rows.getD (base+38) []).take 4=row38 z a
  q39 : (rows.getD (base+39) []).take 4=row39 z a b
  q40 : (rows.getD (base+40) []).take 4=row40 z a b c
  q41 : (rows.getD (base+41) []).take 3=row41 z a b c d
  selected : Selected z.val a.val k.val ((row41 z a b c d).getD 2 0) e.val

theorem caps_phase33_high_fourth_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    ∃ z : Fin 19, ∃ a b c d e k : Fin 2, ActualProfile rows base z a b c d e k := by
  have hw5 := caps_width_five width rows hc
  have hw4 : 4≤width := by omega
  have hw3 : 3≤width := by omega
  obtain ⟨w,A,B,C,D,E,prior⟩ :=
    Terminal33TwoElevenFifth.caps_phase33_two_eleven_fifth_profile width rows hc base hb entry
  obtain ⟨P,Q,R,S,k,old⟩ := prior.prior
  have ports37 := edge_ports width (base+37) _ _
    (actual_edge width rows hc _ (by omega))
  let z0 := (rows.getD (base+37) []).getD 3 0
  have raw37 : (rows.getD (base+37) []).take 4=[12,15,13,z0] := by
    calc
      _ = (rows.getD (base+37) []).take 3 ++ [z0] :=
        take_succ_getD _ 3 (by rw [ports37.1]; omega)
      _ = [12,15,13,z0] := by rw [old.late.q37]; rfl
  have zb : z0≤18 := ports37.2.2.1 z0
    (List.mem_of_mem_take (by rw [raw37]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have q37 : (rows.getD (base+37) []).take 4=[12,15,13,z.val] := raw37
  have original_fourth := take_value _ _ 4 3 (by decide) prior.q37
  have domain : z.val∈[9,10,11] := by
    change (rows.getD (base+37) []).getD 3 0∈[9,10,11]
    rw [original_fourth]
    exact prior.selected.2.1
  obtain ⟨a,acut,out37⟩ := caps_forward_prefix width rows hc base hb
    37 (by decide) 4 (by decide) hw4 4 (by decide)
  have q38 : (rows.getD (base+38) []).take 4=row38 z a := by
    change (rows.getD (base+38) []).take 4=
      (step 37 ((rows.getD (base+37) []).take 4) a.val).take 4 at out37
    simpa only [q37,row38] using out37
  obtain ⟨b,bcut,out38⟩ := caps_forward_prefix width rows hc base hb
    38 (by decide) 4 (by decide) hw4 4 (by decide)
  have q39 : (rows.getD (base+39) []).take 4=row39 z a b := by
    change (rows.getD (base+39) []).take 4=
      (step 38 ((rows.getD (base+38) []).take 4) b.val).take 4 at out38
    simpa only [q38,row39] using out38
  obtain ⟨c,ccut,out39⟩ := caps_forward_prefix width rows hc base hb
    39 (by decide) 4 (by decide) hw4 4 (by decide)
  have q40 : (rows.getD (base+40) []).take 4=row40 z a b c := by
    change (rows.getD (base+40) []).take 4=
      (step 39 ((rows.getD (base+39) []).take 4) c.val).take 4 at out39
    simpa only [q39,row40] using out39
  obtain ⟨d,dcut,out40⟩ := caps_forward_prefix width rows hc base hb
    40 (by decide) 4 (by decide) hw4 3 (by decide)
  have q41 : (rows.getD (base+41) []).take 3=row41 z a b c d := by
    change (rows.getD (base+41) []).take 3=
      (step 40 ((rows.getD (base+40) []).take 4) d.val).take 3 at out40
    simpa only [q40,row41] using out40
  obtain ⟨e,ecut,_⟩ := caps_forward_prefix width rows hc base hb
    41 (by decide) 3 (by decide) hw3 3 (by decide)
  have rec37 := actual_cut width rows hc (base+37) (by omega) 3 hw4 _ q37 a acut
  have first : (z.val+a.val)/10=1 := rec37.symm.trans old.late.cut37
  have rec39 := actual_cut width rows hc (base+39) (by omega) 3 hw4 _ q39 c ccut
  have third : ((row39 z a b).getD 3 0+c.val)/10=k.val :=
    rec39.symm.trans old.late.kcut39.symm
  have rec41 := actual_cut width rows hc (base+41) (by omega) 2 hw3 _ q41 e ecut
  have bridge : ((row41 z a b c d).getD 2 0+e.val)/10=0 :=
    rec41.symm.trans old.late.cut41
  have cropped : (rows.getD (base+41) []).take 2=(row41 z a b c d).take 2 := by
    have q := congrArg (List.take 2) q41
    simpa only [List.take_take,Nat.min_eq_left (by decide : 2≤3)] using q
  have future : (row41 z a b c d).take 2=[2,3+k.val] :=
    cropped.symm.trans old.late.q41
  exact ⟨z,a,b,c,d,e,k,{
    prior := ⟨w,A,B,C,D,E,prior⟩
    late := old.late
    zval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    q37 := q37
    q38 := q38
    q39 := q39
    q40 := q40
    q41 := q41
    selected := certificate z a b c d e k domain first third bridge future }⟩

theorem caps_phase33_high_fourth_future_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    (rows.getD (base+37) []).getD 3 0∈[10,11] ∧
    highCarryAt (rows.getD (base+39) []) (scalarCarry (base+39)) 3=1 ∧
    highCarryAt (rows.getD (base+43) []) (scalarCarry (base+43)) 2=1 ∧
    (rows.getD (base+41) []).take 2=[2,4] ∧
    (rows.getD (base+41) []).getD 2 0∈[4,5,6,7,8,9] := by
  obtain ⟨z,a,b,c,d,e,k,p⟩ := caps_phase33_high_fourth_future_profile width rows hc base hb entry
  obtain ⟨zs,ko⟩ := source_ports _ _ _ _ _ p.selected
  have third := take_value _ _ 3 2 (by decide) p.q41
  have fv := future_values _ _ _ _ _ p.selected
  refine ⟨?_,p.late.kcut39.symm.trans ko,p.late.kcut43.symm.trans ko,?_,?_⟩
  · simpa only [p.zval] using zs
  · simpa only [ko] using p.late.q41
  · simpa only [←third] using fv

theorem caps_phase33_two_eleven_fifth_eight_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11])
    (eight : (rows.getD (base+33) []).getD 4 0=8) : False := by
  have later := (caps_phase33_high_fourth_future_ports width rows hc base hb entry).1
  obtain ⟨w,A,B,C,D,E,p⟩ :=
    Terminal33TwoElevenFifth.caps_phase33_two_eleven_fifth_profile width rows hc base hb entry
  have w8 : w.val=8 := p.wval.trans eight
  have bridge := Terminal33TwoElevenFifth.eight_bridge _ _ _ _ p.selected w8
  have actual9 := (take_value _ _ 4 3 (by decide) p.q37).trans bridge.1
  have impossible : (9:Nat)∈[10,11] := by simpa only [actual9] using later
  exact (by decide : ¬ (9:Nat)∈[10,11]) impossible

theorem caps_phase33_two_eleven_fifth_refined_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (rows.getD (base+33) []).take 4=[10,1,2,11]) :
    (rows.getD (base+33) []).getD 4 0∈[4,9] := by
  have values := Terminal33TwoElevenFifth.caps_phase33_two_eleven_fifth_values
    width rows hc base hb entry
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  rcases values with h4 | h8 | h9
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact Or.inl h4
  · exact False.elim (caps_phase33_two_eleven_fifth_eight_excluded width rows hc base hb entry h8)
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact Or.inr h9

#print axioms caps_phase33_high_fourth_future_profile
#print axioms caps_phase33_high_fourth_future_ports
#print axioms caps_phase33_two_eleven_fifth_eight_excluded
#print axioms caps_phase33_two_eleven_fifth_refined_values
end W20ScalarT240.Terminal37HighFourthFuture
