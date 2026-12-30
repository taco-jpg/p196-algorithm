import P196.W20ScalarT240.Terminal56SixSixteenSixthSourceAlgebra
import P196.W20ScalarT240.Terminal57EightFifthActual
import P196.W20ScalarT240.Terminal56SixFifteenThreeClosedAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixthSource
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal53IncomingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤68) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤68) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        forwardPrefix s ((rows.getD (base+s) []).take k) a.val r := by
  have facts := phase_facts base s hb hs
  have he := actual_edge width rows hc (base+s) facts.1
  have hp := edge_partial_prefix width (base+s) (rows.getD (base+s) [])
    (rows.getD ((base+s+1)%240) []) k he facts.1 hk hkw
  have ha : advance (base+s)=advance s := by
    simp only [advance,facts.2.2]
  rw [facts.2.1,ha] at hp
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at hp
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := partial_edge_forward s _ _ inward hp
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix,List.take_take,Nat.min_eq_left hr] using cropped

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

/-- The complete original16 future and its accepted incoming history remain
attached while the three source-cut6 witnesses are extended on actual rows. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (x : Fin 19) (a b c : Fin 2) : Prop where
  prior : ∃ u y : Fin 19, ∃ t A B C D E F G H : Fin 2,
    Terminal57EightFifth.ActualProfile width rows base u y t A B C D E F G H
  xval : x.val=(rows.getD (base+53) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6
  bcut : b.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6
  ccut : c.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6
  five53 : (rows.getD (base+53) []).take 5=source53 j
  five54 : (rows.getD (base+54) []).take 5=source54 j
  five55 : (rows.getD (base+55) []).take 5=[7,6,3,5,8]
  q53 : (rows.getD (base+53) []).take 6=source53 j ++ [x.val]
  q54 : (rows.getD (base+54) []).take 6=row54 j x a
  q55 : (rows.getD (base+55) []).take 6=row55 j x a b
  q56 : (rows.getD (base+56) []).take 6=row56 j x a b c
  lower53 : j.val=1 ∨ 9≤x.val
  cut55_link : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=
    ((row55 j x a b).getD 5 0+c.val)/10
  cut55_zero : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=0
  selection : Selection j.val x.val a.val ((rows.getD (base+56) []).getD 5 0)

theorem caps_phase56_six_sixteen_source_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16) :
    ∃ j : Fin 3, ∃ x : Fin 19, ∃ a b c : Fin 2,
      ActualProfile width rows base j x a b c := by
  obtain ⟨u56,y57,t56,A57,B58,C59,D60,E61,F62,G63,H64,prior⟩ :=
    Terminal57EightFifth.caps_phase56_six_sixteen_future_profile
      width rows hc base hb h56 hvalue
  obtain ⟨i,k,p,A53,B53,C54,source⟩ := prior.prior
  obtain ⟨j,five53,five54,five55⟩ := family_projection _ _ _ source.literal_rows
  obtain ⟨s,t,u,v,w,z,f,incoming52⟩ := source.incoming52
  have hw7 := prior.width_seven
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have five56 : (rows.getD (base+56) []).take 5=[14,12,6,10,16] := by
    simpa using source.q56
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
  have length53 : (rows.getD (base+53) []).length=width := ports53.1
  let x0 := (rows.getD (base+53) []).getD 5 0
  have raw53 : (rows.getD (base+53) []).take 6=source53 j ++ [x0] := by
    calc
      _ = (rows.getD (base+53) []).take 5 ++ [x0] :=
        take_succ_getD _ 5 (by
          rw [length53]
          exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7)
      _ = source53 j ++ [x0] := congrArg (fun q : List Nat => q ++ [x0]) five53
  have xb : x0≤18 := ports53.2.2.1 x0
    (List.mem_of_mem_take (by rw [raw53]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have q53 : (rows.getD (base+53) []).take 6=source53 j ++ [x.val] := raw53
  have hu : u.val≤18 := Nat.le_of_lt_succ u.isLt
  have hv : v.val≤18 := Nat.le_of_lt_succ v.isLt
  have hw : w.val≤18 := Nat.le_of_lt_succ w.isLt
  have hz : z.val≤18 := Nat.le_of_lt_succ z.isLt
  have hf : f.val≤1 := Nat.le_of_lt_succ f.isLt
  have lower53 : j.val=1 ∨ 9≤x.val := by
    have casesJ : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
    rcases casesJ with hj | hj | hj
    · right
      have ej : j=(0 : Fin 3) := Fin.ext hj
      have literal : (rows.getD (base+53) []).take 6=[12,10,5,6,2,x.val] := by
        simpa [source53,ej] using q53
      have image : row53wide s.val t.val u.val v.val w.val z.val f.val=
          [12,10,5,6,2,x.val] := incoming52.q53.symm.trans literal
      have five : (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=
          [12,10,5,6,2] := congrArg (List.take 5) image
      have value : (row53wide s.val t.val u.val v.val w.val z.val f.val).getD 5 0=x.val := by
        have observed := congrArg (fun q : List Nat => q.getD 5 0) image
        exact observed
      have lower := Terminal56SixFifteenThreeClosed.five_two_sixth_lower
        s.val t.val u.val v.val w.val z.val f.val incoming52.source hu hv hw hz hf five
      simpa only [value] using lower
    · exact Or.inl hj
    · right
      have ej : j=(2 : Fin 3) := Fin.ext hj
      have literal : (rows.getD (base+53) []).take 6=[12,14,10,11,6,x.val] := by
        simpa [source53,ej] using q53
      have image : row53wide s.val t.val u.val v.val w.val z.val f.val=
          [12,14,10,11,6,x.val] := incoming52.q53.symm.trans literal
      have five : (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=
          [12,14,10,11,6] := congrArg (List.take 5) image
      have value : (row53wide s.val t.val u.val v.val w.val z.val f.val).getD 5 0=x.val := by
        have observed := congrArg (fun q : List Nat => q.getD 5 0) image
        exact observed
      have lower := Terminal56SixFifteenThreeClosed.ten_six_sixth_lower
        s.val t.val u.val v.val w.val z.val f.val incoming52.source hu hv hw hz hf five
      simpa only [value] using lower
  obtain ⟨a,acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 6 (by decide) hw6 6 (by decide)
  have q54 : (rows.getD (base+54) []).take 6=row54 j x a := by
    change (rows.getD (base+54) []).take 6=
      (step 53 ((rows.getD (base+53) []).take 6) a.val).take 6 at out53
    rw [q53] at out53
    exact out53
  obtain ⟨b,bcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 6 (by decide) hw6 6 (by decide)
  have q55 : (rows.getD (base+55) []).take 6=row55 j x a b := by
    change (rows.getD (base+55) []).take 6=
      (step 54 ((rows.getD (base+54) []).take 6) b.val).take 6 at out54
    rw [q54] at out54
    exact out54
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 6 (by decide) hw6 6 (by decide)
  have q56 : (rows.getD (base+56) []).take 6=row56 j x a b c := by
    change (rows.getD (base+56) []).take 6=
      (step 55 ((rows.getD (base+55) []).take 6) c.val).take 6 at out55
    rw [q55] at out55
    exact out55
  have gate54 : (row54 j x a).take 5=source54 j := by
    have cropped := congrArg (List.take 5) q54
    have cropEq : (rows.getD (base+54) []).take 5=(row54 j x a).take 5 := by
      simpa only [List.take_take] using cropped
    exact cropEq.symm.trans five54
  have gate55 : (row55 j x a b).take 5=[7,6,3,5,8] := by
    have cropped := congrArg (List.take 5) q55
    have cropEq : (rows.getD (base+55) []).take 5=(row55 j x a b).take 5 := by
      simpa only [List.take_take] using cropped
    exact cropEq.symm.trans five55
  have gate56 : (row56 j x a b c).take 5=[14,12,6,10,16] := by
    have cropped := congrArg (List.take 5) q56
    have cropEq : (rows.getD (base+56) []).take 5=(row56 j x a b c).take 5 := by
      simpa only [List.take_take] using cropped
    exact cropEq.symm.trans five56
  have link55 := actual_cut width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 5 hw6 _ q55 c ccut
  have gate55cut : ((row55 j x a b).getD 5 0+c.val)/10=0 :=
    link55.symm.trans source.cut55five
  have futureValues := (Terminal57EightFifth.sixth_values _ _ _ _ prior.sixth_port).1
  have actual56Cover : (rows.getD (base+56) []).getD 5 0∈
      [2,3,4,6,7,8,11,12,13,15,16,17] := by
    simpa only [prior.uval] using futureValues
  have value56 := take_value _ _ 6 5 (by decide) q56
  have gate56cover : (row56 j x a b c).getD 5 0∈
      [2,3,4,6,7,8,11,12,13,15,16,17] := by
    simpa only [value56] using actual56Cover
  have selected := certificate j x a b c lower53 gate54 gate55 gate56 gate55cut gate56cover
  have selection : Selection j.val x.val a.val
      ((rows.getD (base+56) []).getD 5 0) := by
    simpa only [value56] using selected
  exact ⟨j,x,a,b,c,{
    prior := ⟨u56,y57,t56,A57,B58,C59,D60,E61,F62,G63,H64,prior⟩
    xval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    five53 := five53
    five54 := five54
    five55 := five55
    q53 := q53
    q54 := q54
    q55 := q55
    q56 := q56
    lower53 := lower53
    cut55_link := link55
    cut55_zero := source.cut55five
    selection := selection }⟩

theorem caps_phase56_six_sixteen_seven_sixths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16) :
    (rows.getD (base+56) []).getD 5 0∈[8,11,12,13,15,16,17] := by
  obtain ⟨j,x,a,b,c,p⟩ :=
    caps_phase56_six_sixteen_source_sixth_profile width rows hc base hb h56 hvalue
  exact (selected_values _ _ _ _ p.selection).1

theorem caps_phase56_six_sixteen_source_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hvalue : (rows.getD (base+56) []).getD 4 0=16) :
    ((rows.getD (base+53) []).take 5=[12,10,5,6,2] ∧
      (rows.getD (base+53) []).getD 5 0∈[10,11,15,16]) ∨
    ((rows.getD (base+53) []).take 5=[12,10,5,6,7] ∧
      (rows.getD (base+53) []).getD 5 0∈[0,1,4,5,6]) ∨
    ((rows.getD (base+53) []).take 5=[12,14,10,11,6] ∧
      (rows.getD (base+53) []).getD 5 0∈[9,10,11,14,15,16]) := by
  obtain ⟨j,x,a,b,c,p⟩ :=
    caps_phase56_six_sixteen_source_sixth_profile width rows hc base hb h56 hvalue
  have values := selected_values _ _ _ _ p.selection
  have casesJ : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases casesJ with hj | hj | hj
  · have ej : j=(0 : Fin 3) := Fin.ext hj
    refine Or.inl ⟨?_,?_⟩
    · simpa [source53,ej] using p.five53
    · simpa only [p.xval] using values.2.1 hj
  · have ej : j=(1 : Fin 3) := Fin.ext hj
    refine Or.inr (Or.inl ⟨?_,?_⟩)
    · simpa [source53,ej] using p.five53
    · simpa only [p.xval] using values.2.2.1 hj
  · have ej : j=(2 : Fin 3) := Fin.ext hj
    refine Or.inr (Or.inr ⟨?_,?_⟩)
    · simpa [source53,ej] using p.five53
    · simpa only [p.xval] using values.2.2.2 hj

#print axioms caps_phase56_six_sixteen_source_sixth_profile
#print axioms caps_phase56_six_sixteen_seven_sixths
#print axioms caps_phase56_six_sixteen_source_sixth_values
end W20ScalarT240.Terminal56SixSixteenSixthSource
