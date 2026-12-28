import P196.W20ScalarT240.Terminal17ElevenEightSelectedAlgebra
import P196.W20ScalarT240.Terminal17ElevenNineClosedActual

namespace W20ScalarT240.Terminal17ElevenEightSelected
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤18) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have h : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using h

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

private theorem image_cut_zero (n b : Nat) (hn : n≤6) (hb : b≤1) : (n+b)/10=0 := by omega

private theorem index_zero (k : Nat) (h : 8+k=8) : k=0 := by omega

structure Entry16Profile (rows : List (List Nat)) (base : Nat) (x : Fin 19) (e : Fin 2) : Prop where
  xval : x.val=(rows.getD (base+16) []).getD 7 0
  ecut : e.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8
  recurrence : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 7=(x.val+e.val)/10
  q16 : (rows.getD (base+16) []).take 8=[17,2,14,3,8,3,14,x.val]
  q17 : (rows.getD (base+17) []).take 7=(step 16 [17,2,14,3,8,3,14,x.val] e.val).take 7
  image : (rows.getD (base+17) []).getD 6 0=(x.val+1)%10+4+(x.val+e.val)/10
  lower : 4≤(rows.getD (base+17) []).getD 6 0
  upper : (rows.getD (base+17) []).getD 6 0≤14

structure ActualProfile (rows : List (List Nat)) (base : Nat) (z u v : Fin 19)
    (a b c d : Fin 2) (x : Fin 19) (e : Fin 2) : Prop where
  late : Terminal17ElevenSeventh.ActualProfile rows base 0 z u v a b c d
  early : ∃ i : Fin 2, ∃ y : Fin 19, ∃ E B C D : Fin 2,
    Terminal17ElevenEarlySixth.ActualEarlyProfile rows base i y E B C D
  from16 : Entry16Profile rows base x e
  cut15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 7=1
  q15 : (rows.getD (base+15) []).take 7=[8,11,6,11,13,11,6]
  q16 : (rows.getD (base+16) []).take 7=[17,2,14,3,8,3,14]
  selected : EightSevenths z.val a.val u.val
  q18 : (rows.getD (base+18) []).take 7=[1,15,17,3,3,18,image18 z.val]
  cut18 : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6=0

theorem caps_phase16_seventh_fourteen_link
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (q16seven : (rows.getD (base+16) []).take 7=[17,2,14,3,8,3,14]) :
    ∃ x : Fin 19, ∃ e : Fin 2, Entry16Profile rows base x e := by
  have ports16 := edge_ports width (base+16) _ _
    (actual_edge width rows hc (base+16) (phase_lt base 16 hb (by decide)))
  have lt7 : 7<width := Nat.lt_of_lt_of_le (by decide : 7<8) hw
  let x0 := (rows.getD (base+16) []).getD 7 0
  have q16eight0 : (rows.getD (base+16) []).take 8=[17,2,14,3,8,3,14,x0] := by
    calc
      _ = (rows.getD (base+16) []).take 7 ++ [x0] :=
        take_succ_getD _ 7 (by rw [ports16.1]; exact lt7)
      _ = [17,2,14,3,8,3,14,x0] := congrArg (fun p : List Nat => p ++ [x0]) q16seven
  have xb : x0≤18 := ports16.2.2.1 x0
    (List.mem_of_mem_take (by rw [q16eight0]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xval : x.val=(rows.getD (base+16) []).getD 7 0 := rfl
  have q16eight : (rows.getD (base+16) []).take 8=[17,2,14,3,8,3,14,x.val] := q16eight0
  obtain ⟨e,eraw,t16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 8 (by decide) hw 7 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8 := eraw
  have recurrence := highCarryAt_eq (rows.getD (base+16) [])
    (scalarCarry (base+16)) 7 (by rw [ports16.1]; exact lt7)
  rw [←xval,←ecut] at recurrence
  change (rows.getD (base+17) []).take 7=
    (step 16 ((rows.getD (base+16) []).take 8) e.val).take 7 at t16
  rw [q16eight] at t16
  have value : (rows.getD (base+17) []).getD 6 0=
      (step 16 [17,2,14,3,8,3,14,x.val] e.val).getD 6 0 := by
    have h := congrArg (fun p : List Nat => p.getD 6 0) t16
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
      show 6<7 from by decide,↓reduceIte] using h
  have formula := step16_seventh_fourteen x.val e.val
    (Nat.le_of_lt_succ x.isLt) (Nat.le_of_lt_succ e.isLt)
  have image := value.trans formula.1
  refine ⟨x,e,{
    xval := xval,
    ecut := ecut,
    recurrence := recurrence,
    q16 := q16eight,
    q17 := t16,
    image := image,
    lower := ?_,
    upper := ?_}⟩
  · rw [image]
    exact formula.2.1
  · rw [image]
    exact formula.2.2

theorem caps_low11_high13_eleven_eight_selected_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    ∃ z u v : Fin 19, ∃ a b c d : Fin 2, ∃ x : Fin 19, ∃ e : Fin 2,
      ActualProfile rows base z u v a b c d x e := by
  have hw := Terminal17ElevenWidth.caps_low11_high13_eleven_width_eight
    width rows hc base hb k11 hentry h13one hv
  have h8 := Terminal17ElevenNineClosed.caps_low11_high13_eleven_sixth_eight
    width rows hc base hb k11 hentry h13one hv
  obtain ⟨i,y,E,B,C,D,early⟩ :=
    Terminal17ElevenEarlySixth.caps_low11_high13_eleven_early_seventh_profile
      width rows hc base hb k11 hentry h13one hv
  have source := eight_source_profile i y E B C D early.gate13 early.gate15
    ((take_value _ _ 6 5 (by decide) early.q17).symm.trans h8.1)
  have q15 := early.q15.trans source.2.1
  have q16 := early.q16.trans source.2.2
  obtain ⟨x,e,from16⟩ := caps_phase16_seventh_fourteen_link width rows hc base hb hw q16
  obtain ⟨k,z,u,v,a,b,c,d,late⟩ :=
    Terminal17ElevenSeventh.caps_low11_high13_eleven_seventh_profile
      width rows hc base hb k11 hentry h13one hv
  have k0 := index_zero k.val (late.index.symm.trans h8.1)
  have kk : k=(0 : Fin 2) := Fin.ext k0
  have late0 : Terminal17ElevenSeventh.ActualProfile rows base 0 z u v a b c d := by
    simpa only [kk] using late
  have hz : z.val≤14 := by rw [late0.zval]; exact from16.upper
  have selected := eight_sevenths_selection 0 z.val a.val u.val late0.sources rfl hz
  have row18 := selected_row18 z a u.val selected
  have q18 := late0.q18.trans row18.1
  have ports18 := edge_ports width (base+18) _ _
    (actual_edge width rows hc (base+18) (phase_lt base 18 hb (by decide)))
  have lt6 : 6<width := Nat.lt_of_lt_of_le (by decide : 6<8) hw
  have recurrence := highCarryAt_eq (rows.getD (base+18) [])
    (scalarCarry (base+18)) 6 (by rw [ports18.1]; exact lt6)
  have cell : (rows.getD (base+18) []).getD 6 0=image18 z.val :=
    take_value _ _ 7 6 (by decide) q18
  rw [cell,←late0.bcut] at recurrence
  have cut18 := recurrence.trans
    (image_cut_zero (image18 z.val) b.val row18.2 (Nat.le_of_lt_succ b.isLt))
  exact ⟨z,u,v,a,b,c,d,x,e,{
    late := late0,
    early := ⟨i,y,E,B,C,D,early⟩,
    from16 := from16,
    cut15 := early.ccut.symm.trans source.1,
    q15 := q15,
    q16 := q16,
    selected := selected,
    q18 := q18,
    cut18 := cut18}⟩

theorem caps_low11_high13_eleven_four_sevenths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    EightSevenths ((rows.getD (base+17) []).getD 6 0)
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7)
      ((rows.getD (base+19) []).getD 6 0) ∧
    highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6=0 := by
  obtain ⟨z,u,v,a,b,c,d,x,e,p⟩ :=
    caps_low11_high13_eleven_eight_selected_profile
      width rows hc base hb k11 hentry h13one hv
  refine ⟨?_,p.cut18⟩
  simpa only [p.late.zval,p.late.acut,p.late.uval] using p.selected

#print axioms caps_phase16_seventh_fourteen_link
#print axioms caps_low11_high13_eleven_eight_selected_profile
#print axioms caps_low11_high13_eleven_four_sevenths
end W20ScalarT240.Terminal17ElevenEightSelected
