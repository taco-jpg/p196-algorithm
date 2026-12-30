import P196.W20ScalarT240.Terminal57NineOneAlgebra
import P196.W20ScalarT240.Terminal57NineCompleteActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal57NineOne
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

private theorem actual_cut3
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 4≤width)
    (p : List Nat) (hp : (rows.getD t []).take 4=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 4) :
    highCarryAt (rows.getD t []) (scalarCarry t) 3=(p.getD 3 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 3<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<4) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 3 =
        ((rows.getD t []).getD 3 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 4)/10 :=
      highCarryAt_eq _ _ 3 hi
    _ = (p.getD 3 0+a.val)/10 := by
      rw [take_value _ _ 4 3 (by decide) hp,←ha]

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (w : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ x : Fin 19, ∃ A B C D : Fin 2,
    Terminal57NineComplete.ActualProfile rows base x A B C D
  wval : w.val=(rows.getD (base+57) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4
  bcut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 4
  ccut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 4
  dcut : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 4
  q57 : (rows.getD (base+57) []).take 4=[8,9,1,w.val]
  q58 : (rows.getD (base+58) []).take 4=row58 w.val a
  q59 : (rows.getD (base+59) []).take 4=row59 w.val a b
  q60 : (rows.getD (base+60) []).take 4=row60 w.val a b c
  q61 : (rows.getD (base+61) []).take 3=row61 w.val a b c d
  cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=0
  cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 3=0
  second61 : (rows.getD (base+61) []).getD 1 0=8
  gate57 : (w.val+a.val)/10=0
  gate59 : ((row59 w.val a b).getD 3 0+c.val)/10=0
  selection : Selection w.val a.val c.val ((row60 w.val a b c).getD 3 0)
    ((row61 w.val a b c d).getD 2 0)
  last_zero : (row60 w.val a b c).getD 3 0=9 → d.val=0

/-- The complete pair-nine profile supplies the old cut3 values. All four new
cut4 inlets remain attached to the original rows and scalar times. -/
theorem caps_phase57_nine_one_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 3=[8,9,1]) :
    ∃ w : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base w a b c d := by
  have hw : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have pair : (rows.getD (base+57) []).take 2=[8,9] := by
    simpa only [List.take_take] using congrArg (List.take 2) hentry
  obtain ⟨x,A,B,C,D,old⟩ :=
    Terminal57NineComplete.caps_phase57_nine_complete_profile width rows hc base hb pair
  have third57 : (rows.getD (base+57) []).getD 2 0=1 :=
    take_value _ _ 3 2 (by decide) hentry
  have selectedOld := old_one _ _ _ _ old.selection (old.third57_eq.trans third57)
  have cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=0 :=
    old.carry57_eq.symm.trans selectedOld.1
  have cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 3=0 :=
    old.carry59_eq.symm.trans selectedOld.2.1
  have second61 : (rows.getD (base+61) []).getD 1 0=8 := selectedOld.2.2
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let w0 := (rows.getD (base+57) []).getD 3 0
  have q57raw : (rows.getD (base+57) []).take 4=[8,9,1,w0] := by
    calc
      _ = (rows.getD (base+57) []).take 3 ++ [w0] :=
        take_succ_getD _ 3 (by rw [ports57.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [8,9,1,w0] := congrArg (fun q : List Nat => q ++ [w0]) hentry
  have wb : w0≤18 := ports57.2.2.1 w0
    (List.mem_of_mem_take (by rw [q57raw]; simp))
  let w : Fin 19 := ⟨w0,Nat.lt_succ_of_le wb⟩
  have q57 : (rows.getD (base+57) []).take 4=[8,9,1,w.val] := q57raw
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 4 (by decide) hw 4 (by decide)
  have q58 : (rows.getD (base+58) []).take 4=row58 w.val a := by
    change (rows.getD (base+58) []).take 4=
      (step 57 ((rows.getD (base+57) []).take 4) a.val).take 4 at out57
    simpa only [q57,row58] using out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 4 (by decide) hw 4 (by decide)
  have q59 : (rows.getD (base+59) []).take 4=row59 w.val a b := by
    change (rows.getD (base+59) []).take 4=
      (step 58 ((rows.getD (base+58) []).take 4) b.val).take 4 at out58
    simpa only [q58,row59] using out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 4 (by decide) hw 4 (by decide)
  have q60 : (rows.getD (base+60) []).take 4=row60 w.val a b c := by
    change (rows.getD (base+60) []).take 4=
      (step 59 ((rows.getD (base+59) []).take 4) c.val).take 4 at out59
    simpa only [q59,row60] using out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 4 (by decide) hw 3 (by decide)
  have q61 : (rows.getD (base+61) []).take 3=row61 w.val a b c d := by
    change (rows.getD (base+61) []).take 3=
      (step 60 ((rows.getD (base+60) []).take 4) d.val).take 3 at out60
    simpa only [q60,row61] using out60
  have link57 := actual_cut3 width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) hw _ q57 a acut
  have gate57 : (w.val+a.val)/10=0 := link57.symm.trans cut57
  have link59 := actual_cut3 width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) hw _ q59 c ccut
  have gate59 : ((row59 w.val a b).getD 3 0+c.val)/10=0 :=
    link59.symm.trans cut59
  have laterValues := Terminal57SixtyFive.caps_phase61_refined_thirds width rows hc base hb
  have thirdValues : (rows.getD (base+61) []).getD 2 0∈[11,12,16,17] := by
    rw [second61] at laterValues
    simpa [Terminal57SixtyFive.ThirdValues61] using laterValues
  have value61 : (rows.getD (base+61) []).getD 2 0=
      (row61 w.val a b c d).getD 2 0 := take_value _ _ 3 2 (by decide) q61
  have result := certificate w a b c d gate57 gate59
    (by rw [←value61]; exact thirdValues)
  exact ⟨w,a,b,c,d,{
    prior := ⟨x,A,B,C,D,old⟩
    wval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    cut57 := cut57
    cut59 := cut59
    second61 := second61
    gate57 := gate57
    gate59 := gate59
    selection := result.1
    last_zero := result.2 }⟩

/-- This uses the accepted moving low-dead-end theorem on the actual59/60/61
rows at cut4. The target cut3 is neither a fresh bit nor a public assumption. -/
theorem caps_phase59_60_nine_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q59 : (rows.getD (base+59) []).take 4=[15,16,11,9])
    (q60 : (rows.getD (base+60) []).take 4=[11,14,3,9])
    (cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 4=0)
    (cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 4=0) :
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=1 := by
  have hw : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have next59 : (base+59+1)%240=base+60 := by omega
  have next60 : (base+60+1)%240=base+61 := by omega
  have prev60 : base+60-1=base+59 := by omega
  have edge59 : edgeB width (base+59) (rows.getD (base+59) [])
      (rows.getD (base+60) [])=true := by
    simpa only [next59] using
      actual_edge width rows hc (base+59) (phase_lt base 59 hb (by decide))
  have edge60 : edgeB width (base+60) (rows.getD (base+60) [])
      (rows.getD (base+61) [])=true := by
    simpa only [next60] using
      actual_edge width rows hc (base+60) (phase_lt base 60 hb (by decide))
  have ports60 := edge_ports width (base+60) _ _ edge60
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc (base+61) (phase_lt base 61 hb (by decide)))
  have low59 : lowCarryAt (rows.getD (base+59) [])
      (leftLow (base+59) (cut (base+59))) 4=1 := by
    unfold lowCarryAt
    rw [q59]
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have low60 : lowCarryAt (rows.getD (base+60) [])
      (leftLow (base+60) (cut (base+60))) 4=0 := by
    unfold lowCarryAt
    rw [q60]
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have fourth60 : (rows.getD (base+60) []).getD 3 0=9 :=
    take_value _ _ 4 3 (by decide) q60
  have digit60 : highDigitAt (rows.getD (base+60) []) (scalarCarry (base+60)) 3=9 := by
    simpa only [fourth60,cut60] using
      highDigitAt_eq (rows.getD (base+60) []) (scalarCarry (base+60)) 3
        (by rw [ports60.1]; exact Nat.lt_of_lt_of_le (by decide : 3<4) hw)
  have bound := ports61.2.2.2.2.1 3
  have nonzero : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3≠0 := by
    intro zero
    exact MovingColumnDeadEnds.moving_no_low_dead_end width (base+60)
      (rows.getD (base+59) []) (rows.getD (base+60) []) (rows.getD (base+61) [])
      (by simpa only [prev60] using edge59) edge60
      (by rw [prev60]; rcases hb with rfl | rfl | rfl <;> decide +kernel)
      (by rw [prev60]; rcases hb with rfl | rfl | rfl <;> decide +kernel)
      (by rcases hb with rfl | rfl | rfl <;> decide +kernel)
      (by rcases hb with rfl | rfl | rfl <;> decide +kernel)
      4 (by decide) hw
      (by simpa only [prev60] using low59)
      (by simpa only [prev60] using cut59) low60 cut60
      (by simpa only [next60] using zero) digit60
  omega

theorem caps_phase57_nine_one_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 3=[8,9,1]) :
    (rows.getD (base+57) []).getD 3 0∈[0,1,3,5,7,8] ∧
    (rows.getD (base+60) []).getD 3 0∈[8,9,17,18] ∧
    ((rows.getD (base+61) []).getD 2 0=11 ∨
      (rows.getD (base+61) []).getD 2 0=12) := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase57_nine_one_profile width rows hc base hb hentry
  have values := selected_values _ _ _ _ _ p.selection
  refine ⟨?_,?_,?_⟩
  · rw [←p.wval]
    exact values.1
  · rw [take_value _ _ 4 3 (by decide) p.q60]
    exact values.2.1
  · rw [take_value _ _ 3 2 (by decide) p.q61]
    exact values.2.2

theorem caps_phase57_nine_one_dead_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 3=[8,9,1])
    (entry : ((rows.getD (base+57) []).getD 3 0=3 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1) ∨
      ((rows.getD (base+57) []).getD 3 0=8 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=0)) :
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3=1 ∧
    (rows.getD (base+61) []).getD 2 0=12 ∧
    (rows.getD (base+65) []).getD 1 0=17 := by
  obtain ⟨w,a,b,c,d,p⟩ := caps_phase57_nine_one_profile width rows hc base hb hentry
  have localEntry : (w.val=3 ∧ a.val=1) ∨ (w.val=8 ∧ a.val=0) := by
    simpa only [p.wval,p.acut] using entry
  have selected := dead_of_selection _ _ _ _ _ p.selection localEntry
  have rowsDead := dead_rows w.val a b c localEntry selected.1
  have q59 : (rows.getD (base+59) []).take 4=[15,16,11,9] :=
    p.q59.trans rowsDead.1
  have q60 : (rows.getD (base+60) []).take 4=[11,14,3,9] :=
    p.q60.trans rowsDead.2
  have cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 4=0 :=
    p.ccut.symm.trans selected.1
  have cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 4=0 :=
    p.dcut.symm.trans (p.last_zero selected.2.1)
  have cut61 := caps_phase59_60_nine_cut_one width rows hc base hb q59 q60 cut59 cut60
  have third61 : (rows.getD (base+61) []).getD 2 0=12 :=
    (take_value _ _ 3 2 (by decide) p.q61).trans selected.2.2
  obtain ⟨x,A,B,C,D,prior⟩ := p.prior
  have future := prior.later61.selection
  rw [p.second61,third61,cut61] at future
  exact ⟨cut61,third61,later_seventeen _ future⟩

#print axioms caps_phase57_nine_one_profile
#print axioms caps_phase59_60_nine_cut_one
#print axioms caps_phase57_nine_one_values
#print axioms caps_phase57_nine_one_dead_future
end W20ScalarT240.Terminal57NineOne
