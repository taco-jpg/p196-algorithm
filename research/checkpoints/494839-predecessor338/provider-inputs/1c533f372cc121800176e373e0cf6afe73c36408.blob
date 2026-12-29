import P196.W20ScalarT240.Terminal57NineCompleteAlgebra
import P196.W20ScalarT240.Terminal57SixtyFiveRefined
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal57NineComplete
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal57NineThird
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

private theorem head_domains (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    headDomain (base+58)=[16] ∧ headDomain (base+59)=[15] ∧
    headDomain (base+60)=[11] ∧ headDomain (base+61)=[7] := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem actual_heads (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+58) []).getD 0 0=16 ∧
    (rows.getD (base+59) []).getD 0 0=15 ∧
    (rows.getD (base+60) []).getD 0 0=11 ∧
    (rows.getD (base+61) []).getD 0 0=7 := by
  have domains := head_domains base hb
  have h58 := caps_head_domain width rows hc (base+58) (phase_lt base 58 hb (by decide))
  have h59 := caps_head_domain width rows hc (base+59) (phase_lt base 59 hb (by decide))
  have h60 := caps_head_domain width rows hc (base+60) (phase_lt base 60 hb (by decide))
  have h61 := caps_head_domain width rows hc (base+61) (phase_lt base 61 hb (by decide))
  rw [domains.1] at h58
  rw [domains.2.1] at h59
  rw [domains.2.2.1] at h60
  rw [domains.2.2.2] at h61
  exact ⟨by simpa only [headDigit,List.mem_singleton] using h58,
    by simpa only [headDigit,List.mem_singleton] using h59,
    by simpa only [headDigit,List.mem_singleton] using h60,
    by simpa only [headDigit,List.mem_singleton] using h61⟩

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

private theorem actual_cut2
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 3≤width)
    (p : List Nat) (hp : (rows.getD t []).take 3=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 3) :
    highCarryAt (rows.getD t []) (scalarCarry t) 2=(p.getD 2 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 2<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 2<3) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 2 =
        ((rows.getD t []).getD 2 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 3)/10 :=
      highCarryAt_eq _ _ 2 hi
    _ = (p.getD 2 0+a.val)/10 := by
      rw [take_value _ _ 3 2 (by decide) hp,←ha]

private theorem second61_values (y z : Nat)
    (h : Terminal57SixtyFive.ThirdValues61 y z) : y∈[1,4,6,8] := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp

private theorem second_four_third_upper (y z : Nat)
    (h : Terminal57SixtyFive.ThirdValues61 y z) (hy : y=4) : z≤7 := by
  simp only [Terminal57SixtyFive.ThirdValues61,List.mem_cons,List.not_mem_nil,
    or_false] at h
  omega

/-- The moving60 edge uses its actual cut4 inlet. Its cut3 is fixed on
that same source row; the phase61 bound is the accepted correlated profile. -/
theorem caps_phase60_nine_second_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h60 : (rows.getD (base+60) []).take 3=[11,14,9])
    (hcut : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 3=0)
    (hy : (rows.getD (base+61) []).getD 1 0=4) : False := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have ports := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  let w := (rows.getD (base+60) []).getD 3 0
  have q60 : (rows.getD (base+60) []).take 4=[11,14,9,w] := by
    calc
      _ = (rows.getD (base+60) []).take 3 ++ [w] :=
        take_succ_getD _ 3 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [11,14,9,w] := congrArg (fun q : List Nat => q ++ [w]) h60
  obtain ⟨D,Dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 4 (by decide) hw4 3 (by decide)
  have q61 : (rows.getD (base+61) []).take 3=(step 60 [11,14,9,w] D.val).take 3 := by
    change (rows.getD (base+61) []).take 3=
      (step 60 ((rows.getD (base+60) []).take 4) D.val).take 3 at out60
    rw [q60] at out60
    exact out60
  have link := actual_cut3 width rows hc (base+60)
    (phase_lt base 60 hb (by decide)) hw4 _ q60 D Dcut
  change highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 3=
    (w+D.val)/10 at link
  have quotient : (w+D.val)/10=0 := link.symm.trans hcut
  have lower := moving_sixty_lower w D.val quotient
  have value61 := take_value _ _ 3 2 (by decide) q61
  change (rows.getD (base+61) []).getD 2 0=(step 60 [11,14,9,w] D.val).getD 2 0 at value61
  rw [←value61] at lower
  have upper := second_four_third_upper _ _
    (Terminal57SixtyFive.caps_phase61_refined_thirds width rows hc base hb) hy
  exact (by decide : ¬ (9≤7)) (Nat.le_trans lower upper)

/-- Complete pair-nine transport. All four omitted suffixes belong to the
original57..60 rows, and the complete61/65/69 history is retained. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  later61 : Terminal57SixtyFive.Actual61Profile rows base
  third57_eq : x.val=(rows.getD (base+57) []).getD 2 0
  carry57_eq : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3
  carry58_eq : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 3
  carry59_eq : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 3
  carry60_eq : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 3
  prefix57 : (rows.getD (base+57) []).take 3=[8,9,x.val]
  prefix58 : (rows.getD (base+58) []).take 3=row58 x a
  prefix59 : (rows.getD (base+59) []).take 3=row59 x a b
  prefix60 : (rows.getD (base+60) []).take 3=row60 x a b c
  prefix61 : (rows.getD (base+61) []).take 2=row61 x a b c d
  cut57_two : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 2=0
  cut59_two : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 2=1
  selection : Selection x.val a.val c.val ((rows.getD (base+61) []).getD 1 0)
  third57_values : x.val∈[0,1,2,3,5,7]
  second61_values : (rows.getD (base+61) []).getD 1 0∈[6,8]

theorem caps_phase57_nine_complete_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 2=[8,9]) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base x a b c d := by
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  have heads := actual_heads width rows hc base hb
  have later := Terminal57SixtyFive.caps_phase61_refined_profile width rows hc base hb
  have old_values := Terminal57SixtyFive.caps_phase61_refined_thirds width rows hc base hb
  have last_values : (rows.getD (base+61) []).getD 1 0∈[1,4,6,8] :=
    second61_values _ _ old_values
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let x0 := (rows.getD (base+57) []).getD 2 0
  have p57raw : (rows.getD (base+57) []).take 3=[8,9,x0] := by
    calc
      _ = (rows.getD (base+57) []).take 2 ++ [x0] :=
        take_succ_getD _ 2 (by rw [ports57.1]; exact Nat.lt_of_lt_of_le (by decide) hw3)
      _ = [8,9,x0] := congrArg (fun q : List Nat => q ++ [x0]) hentry
  have xb : x0≤18 := ports57.2.2.1 x0
    (List.mem_of_mem_take (by rw [p57raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xeq : x.val=(rows.getD (base+57) []).getD 2 0 := rfl
  have p57 : (rows.getD (base+57) []).take 3=[8,9,x.val] := p57raw
  obtain ⟨a,acut,e57⟩ := actual_forward width rows hc base hb
    57 (by decide) 3 (by decide) hw3 3 (by decide)
  have p58 : (rows.getD (base+58) []).take 3=row58 x a := by
    change (rows.getD (base+58) []).take 3=
      (step 57 ((rows.getD (base+57) []).take 3) a.val).take 3 at e57
    simpa only [p57,row58] using e57
  obtain ⟨b,bcut,e58⟩ := actual_forward width rows hc base hb
    58 (by decide) 3 (by decide) hw3 3 (by decide)
  have p59 : (rows.getD (base+59) []).take 3=row59 x a b := by
    change (rows.getD (base+59) []).take 3=
      (step 58 ((rows.getD (base+58) []).take 3) b.val).take 3 at e58
    simpa only [p58,row59] using e58
  obtain ⟨c,ccut,e59⟩ := actual_forward width rows hc base hb
    59 (by decide) 3 (by decide) hw3 3 (by decide)
  have p60 : (rows.getD (base+60) []).take 3=row60 x a b c := by
    change (rows.getD (base+60) []).take 3=
      (step 59 ((rows.getD (base+59) []).take 3) c.val).take 3 at e59
    simpa only [p59,row60] using e59
  obtain ⟨d,dcut,e60⟩ := actual_forward width rows hc base hb
    60 (by decide) 3 (by decide) hw3 2 (by decide)
  have p61 : (rows.getD (base+61) []).take 2=row61 x a b c d := by
    change (rows.getD (base+61) []).take 2=
      (step 60 ((rows.getD (base+60) []).take 3) d.val).take 2 at e60
    simpa only [p60,row61] using e60
  have gate58 : (row58 x a).getD 0 0=16 :=
    (take_value _ _ 3 0 (by decide) p58).symm.trans heads.1
  have gate59 : (row59 x a b).getD 0 0=15 :=
    (take_value _ _ 3 0 (by decide) p59).symm.trans heads.2.1
  have gate60 : (row60 x a b c).getD 0 0=11 :=
    (take_value _ _ 3 0 (by decide) p60).symm.trans heads.2.2.1
  have gate61 : (row61 x a b c d).getD 0 0=7 :=
    (take_value _ _ 2 0 (by decide) p61).symm.trans heads.2.2.2
  have value61 : (rows.getD (base+61) []).getD 1 0=(row61 x a b c d).getD 1 0 :=
    take_value _ _ 2 1 (by decide) p61
  have selected := certificate x a b c d gate58 gate59 gate60 gate61
    (by rw [←value61]; exact last_values)
  have not_four : (row61 x a b c d).getD 1 0≠4 := by
    intro four
    have bad := selected.2.2.2 four
    have q60 : (rows.getD (base+60) []).take 3=[11,14,9] := p60.trans bad.1
    have cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 3=0 :=
      dcut.symm.trans bad.2
    exact caps_phase60_nine_second_four_excluded width rows hc base hb
      q60 cut60 (value61.trans four)
  have chosen : Selection x.val a.val c.val ((rows.getD (base+61) []).getD 1 0) := by
    rw [value61]
    exact selection_of_not_four _ _ _ _ _ selected.1 not_four
  have values := selected_values _ _ _ _ chosen
  have link57 := actual_cut2 width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) hw3 _ p57 a acut
  change highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 2=
    (x.val+a.val)/10 at link57
  have cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 2=0 :=
    link57.trans selected.2.1
  have link59 := actual_cut2 width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) hw3 _ p59 c ccut
  have cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 2=1 :=
    link59.trans selected.2.2.1
  exact ⟨x,a,b,c,d,{
    later61 := later
    third57_eq := xeq
    carry57_eq := acut
    carry58_eq := bcut
    carry59_eq := ccut
    carry60_eq := dcut
    prefix57 := p57
    prefix58 := p58
    prefix59 := p59
    prefix60 := p60
    prefix61 := p61
    cut57_two := cut57
    cut59_two := cut59
    selection := chosen
    third57_values := values.1
    second61_values := values.2 }⟩

theorem caps_phase57_nine_complete_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 2=[8,9]) :
    (rows.getD (base+57) []).getD 2 0∈[0,1,2,3,5,7] ∧
    (rows.getD (base+61) []).getD 1 0∈[6,8] ∧
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 2=0 ∧
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 2=1 := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase57_nine_complete_profile width rows hc base hb hentry
  have thirds : (rows.getD (base+57) []).getD 2 0∈[0,1,2,3,5,7] := by
    rw [←p.third57_eq]
    exact p.third57_values
  exact ⟨thirds,p.second61_values,p.cut57_two,p.cut59_two⟩

theorem caps_phase57_nine_complete_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 2=[8,9]) :
    Selection ((rows.getD (base+57) []).getD 2 0)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3)
      (highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 3)
      ((rows.getD (base+61) []).getD 1 0) := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase57_nine_complete_profile width rows hc base hb hentry
  simpa only [p.third57_eq,p.carry57_eq,p.carry59_eq] using p.selection

#print axioms caps_phase60_nine_second_four_excluded
#print axioms caps_phase57_nine_complete_profile
#print axioms caps_phase57_nine_complete_values
#print axioms caps_phase57_nine_complete_selection
end W20ScalarT240.Terminal57NineComplete
