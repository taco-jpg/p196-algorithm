import P196.W20ScalarT240.Terminal56SixProfileAlgebra

namespace W20ScalarT240.Terminal56SixProfile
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

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤64) :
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
    (s : Nat) (hs : s≤64) (k : Nat) (hk : 0<k) (hkw : k≤width)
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

private theorem actual_cut4
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 5≤width)
    (p : List Nat) (hp : (rows.getD t []).take 5=p)
    (e : Fin 2) (he : e.val=highCarryAt (rows.getD t []) (scalarCarry t) 5) :
    highCarryAt (rows.getD t []) (scalarCarry t) 4=(p.getD 4 0+e.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 4<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 4 =
        ((rows.getD t []).getD 4 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 5)/10 :=
      highCarryAt_eq _ _ 4 hi
    _ = (p.getD 4 0+e.val)/10 := by
      rw [take_value _ _ 5 4 (by decide) hp,←he]

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w x : Fin 19) (d e a : Fin 2) : Prop where
  future : Terminal57SixtyFive.Actual57Profile rows base 9
  wval : w.val=(rows.getD (base+56) []).getD 3 0
  xval : x.val=(rows.getD (base+56) []).getD 4 0
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4
  ecut : e.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5
  acut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4
  q56four : (rows.getD (base+56) []).take 4=[14,12,6,w.val]
  q56five : (rows.getD (base+56) []).take 5=[14,12,6,w.val,x.val]
  q57four : (rows.getD (base+57) []).take 4=row57 w.val x e
  cut56_link : d.val=(x.val+e.val)/10
  inverse : w.val=1 ∨ w.val=10
  selection : FifthProfile w.val x.val d.val a.val (row57 w.val x e)
  future_selection : FuturePort ((rows.getD (base+57) []).getD 3 0)
    (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)
    ((rows.getD (base+61) []).getD 1 0)
    ((rows.getD (base+61) []).getD 2 0)
    (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
    ((rows.getD (base+65) []).getD 1 0)
    (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2)

/-- Width and all inlets are derived from the original caps. The two depth56
inlets are linked by the same source coefficient, not identified. -/
theorem caps_phase56_six_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h57 : (rows.getD (base+57) []).take 3=[8,9,7]) :
    ∃ w x : Fin 19, ∃ d e a : Fin 2, ActualProfile rows base w x d e a := by
  have hw := caps_width_five width rows hc
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw
  have ports := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) (phase_lt base 56 hb (by decide)))
  let fourthValue := (rows.getD (base+56) []).getD 3 0
  have q56raw : (rows.getD (base+56) []).take 4=[14,12,6,fourthValue] := by
    calc
      _ = (rows.getD (base+56) []).take 3 ++ [fourthValue] :=
        take_succ_getD _ 3 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [14,12,6,fourthValue] :=
        congrArg (fun q : List Nat => q ++ [fourthValue]) h56
  have wb : fourthValue≤18 := ports.2.2.1 fourthValue
    (List.mem_of_mem_take (by rw [q56raw]; simp))
  let w : Fin 19 := ⟨fourthValue,Nat.lt_succ_of_le wb⟩
  have q56four : (rows.getD (base+56) []).take 4=[14,12,6,w.val] := q56raw
  obtain ⟨d,dcut,out56four⟩ := actual_forward width rows hc base hb
    56 (by decide) 4 (by decide) hw4 3 (by decide)
  have image3 : (step 56 [14,12,6,w.val] d.val).take 3=[8,9,7] := by
    change (rows.getD (base+57) []).take 3=
      (step 56 ((rows.getD (base+56) []).take 4) d.val).take 3 at out56four
    rw [q56four] at out56four
    exact out56four.symm.trans h57
  have inverse := fourth_inverse w d image3
  let fifthValue := (rows.getD (base+56) []).getD 4 0
  have q56fiveRaw : (rows.getD (base+56) []).take 5=
      [14,12,6,w.val,fifthValue] := by
    calc
      _ = (rows.getD (base+56) []).take 4 ++ [fifthValue] :=
        take_succ_getD _ 4 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 4<5) hw)
      _ = [14,12,6,w.val,fifthValue] :=
        congrArg (fun q : List Nat => q ++ [fifthValue]) q56four
  have xb : fifthValue≤18 := ports.2.2.1 fifthValue
    (List.mem_of_mem_take (by rw [q56fiveRaw]; simp))
  let x : Fin 19 := ⟨fifthValue,Nat.lt_succ_of_le xb⟩
  have q56five : (rows.getD (base+56) []).take 5=[14,12,6,w.val,x.val] :=
    q56fiveRaw
  obtain ⟨e,ecut,out56five⟩ := actual_forward width rows hc base hb
    56 (by decide) 5 (by decide) hw 4 (by decide)
  have q57four : (rows.getD (base+57) []).take 4=row57 w.val x e := by
    change (rows.getD (base+57) []).take 4=
      (step 56 ((rows.getD (base+56) []).take 5) e.val).take 4 at out56five
    rw [q56five] at out56five
    exact out56five
  have link56 := actual_cut4 width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) hw _ q56five e ecut
  have dlink : d.val=(x.val+e.val)/10 := dcut.trans link56
  have future := Terminal57SixtyFive.caps_phase57_refined_profile
    width rows hc base hb 9 (Or.inr rfl) h57
  obtain ⟨Y,a,b,c,d57,prior⟩ := future.earlier57
  have value57 : (rows.getD (base+57) []).getD 3 0=(row57 w.val x e).getD 3 0 :=
    take_value _ _ 4 3 (by decide) q57four
  have port : Port ((rows.getD (base+57) []).getD 3 0)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4) :=
    port_of_selection 9 _ _ _ _ _ _ _ future.selection rfl
  rw [value57,←prior.carry57_eq] at port
  have selected := certificate w.val x e a inverse port
  have selection : FifthProfile w.val x.val d.val a.val (row57 w.val x e) := by
    rw [dlink]
    exact selected
  have values := selected_values _ _ _ _ _ selection
  have fourthBound : (rows.getD (base+57) []).getD 3 0<10 := by
    rw [value57]
    exact values.2.2.2
  have futureSelection := future_of_selection 9 _ _ _ _ _ _ _
    future.selection rfl fourthBound
  exact ⟨w,x,d,e,a,{
    future := future,
    wval := rfl,
    xval := rfl,
    dcut := dcut,
    ecut := ecut,
    acut := prior.carry57_eq,
    q56four := q56four,
    q56five := q56five,
    q57four := q57four,
    cut56_link := dlink,
    inverse := inverse,
    selection := selection,
    future_selection := futureSelection }⟩

theorem caps_phase56_six_fifth_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h57 : (rows.getD (base+57) []).take 3=[8,9,7]) :
    (rows.getD (base+56) []).getD 4 0∈[2,3,6,7,11,12,15,16] ∧
    (rows.getD (base+57) []).getD 3 0∈[3,4,7,8] := by
  obtain ⟨w,x,d,e,a,p⟩ := caps_phase56_six_profile width rows hc base hb h56 h57
  have values := selected_values _ _ _ _ _ p.selection
  constructor
  · rw [←p.xval]
    exact values.1
  · rw [take_value _ _ 4 3 (by decide) p.q57four]
    exact values.2.2.1

theorem caps_phase56_six_future_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h57 : (rows.getD (base+57) []).take 3=[8,9,7]) :
    FuturePort ((rows.getD (base+57) []).getD 3 0)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)
      ((rows.getD (base+61) []).getD 1 0)
      ((rows.getD (base+61) []).getD 2 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
      ((rows.getD (base+65) []).getD 1 0)
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2) := by
  obtain ⟨w,x,d,e,a,p⟩ := caps_phase56_six_profile width rows hc base hb h56 h57
  exact p.future_selection

theorem caps_phase56_six_cut57_zero_and_later
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h57 : (rows.getD (base+57) []).take 3=[8,9,7]) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=0 ∧
    (rows.getD (base+61) []).getD 1 0=6 ∧
    (rows.getD (base+61) []).getD 2 0∈[4,8,9] := by
  obtain ⟨w,x,d,e,a,p⟩ := caps_phase56_six_profile width rows hc base hb h56 h57
  have values := future_values _ _ _ _ _ _ _ p.future_selection
  obtain ⟨Y,A,B,C,D,prior⟩ := p.future.earlier57
  have cut := prior.cut57_link
  rw [prior.fourth57_eq,prior.carry57_eq] at cut
  exact ⟨cut.trans values.1,values.2⟩

#print axioms caps_phase56_six_profile
#print axioms caps_phase56_six_fifth_cover
#print axioms caps_phase56_six_future_selection
#print axioms caps_phase56_six_cut57_zero_and_later
end W20ScalarT240.Terminal56SixProfile
