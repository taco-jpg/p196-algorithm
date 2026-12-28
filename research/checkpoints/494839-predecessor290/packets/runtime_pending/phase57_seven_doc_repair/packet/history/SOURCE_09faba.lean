import P196.W20ScalarT240.Terminal57SevenThirdAlgebra
import P196.W20ScalarT240.Terminal61TwoActual

namespace W20ScalarT240.Terminal57SevenThird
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

/-- Only the exterior checker is transported; the omitted suffix and scalar
inlet remain at the original time. Moving phase64 crops two cells to one. -/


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

/-- All coefficients, four cut2 witnesses, and five prefixes belong to the
same original caps rows and base. The phase62 cut remains independent. -/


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

/-- The four cut3 inlets and the complete later cut2 profile use the same rows. -/


/-- All four actual cut3 witnesses and the complete61 cut2 profile refer to
the same original caps rows. Neither phase58 nor phase60 is collapsed. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  later61 : ∃ y : Fin 19, ∃ e f g h : Fin 2,
    Terminal61Two.ActualProfile rows base y e f g h
  third57_eq : x.val=(rows.getD (base+57) []).getD 2 0
  carry57_eq : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3
  carry58_eq : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 3
  carry59_eq : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 3
  carry60_eq : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 3
  prefix57 : (rows.getD (base+57) []).take 3=[8,7,x.val]
  prefix58 : (rows.getD (base+58) []).take 3=row58 x a
  prefix59 : (rows.getD (base+59) []).take 3=row59 x a b
  prefix60 : (rows.getD (base+60) []).take 3=row60 x a b c
  prefix61 : (rows.getD (base+61) []).take 2=row61 x a b c d
  selection : Selection x.val a.val b.val ((rows.getD (base+61) []).getD 1 0)
  carry59_one : c.val=1
  prefix59_two : (rows.getD (base+59) []).take 2=[15,12]
  prefix60_two : (rows.getD (base+60) []).take 2=[11,5]
  third59_values : (rows.getD (base+59) []).getD 2 0∈[4,5]
  third60_values : (rows.getD (base+60) []).getD 2 0∈[10,12]
  third57_values : x.val∈[0,4]
  second61_values : (rows.getD (base+61) []).getD 1 0∈[6,8]

theorem caps_phase57_seven_third_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 2=[8,7]) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base x a b c d := by
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  have heads := actual_heads width rows hc base hb
  obtain ⟨y,e,f,g,h,later⟩ := Terminal61Two.caps_phase61_two_profile width rows hc base hb
  have last_values : (rows.getD (base+61) []).getD 1 0∈[1,4,6,8] := by
    have hv := Terminal61Two.selected_values y.val e.val later.selection
    simpa only [later.second61_eq] using hv
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let x0 := (rows.getD (base+57) []).getD 2 0
  have p57raw : (rows.getD (base+57) []).take 3=[8,7,x0] := by
    calc
      _ = (rows.getD (base+57) []).take 2 ++ [x0] :=
        take_succ_getD _ 2 (by rw [ports57.1]; exact Nat.lt_of_lt_of_le (by decide) hw3)
      _ = [8,7,x0] := congrArg (fun q : List Nat => q ++ [x0]) hentry
  have xb : x0≤18 := ports57.2.2.1 x0
    (List.mem_of_mem_take (by rw [p57raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xeq : x.val=(rows.getD (base+57) []).getD 2 0 := rfl
  have p57 : (rows.getD (base+57) []).take 3=[8,7,x.val] := p57raw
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
  have rule : Selection x.val a.val b.val ((rows.getD (base+61) []).getD 1 0) := by
    rw [value61]
    exact selected.1
  have cover := selected_values _ _ _ _ rule
  have p59two : (rows.getD (base+59) []).take 2=[15,12] := by
    have crop : ((rows.getD (base+59) []).take 3).take 2=(row59 x a b).take 2 :=
      congrArg (List.take 2) p59
    simp only [List.take_take] at crop
    exact crop.trans selected.2.2.1
  have p60two : (rows.getD (base+60) []).take 2=[11,5] := by
    have crop : ((rows.getD (base+60) []).take 3).take 2=(row60 x a b c).take 2 :=
      congrArg (List.take 2) p60
    simp only [List.take_take] at crop
    exact crop.trans selected.2.2.2.1
  have values59 : (rows.getD (base+59) []).getD 2 0∈[4,5] := by
    rw [take_value _ _ 3 2 (by decide) p59]
    exact selected.2.2.2.2.1
  have values60 : (rows.getD (base+60) []).getD 2 0∈[10,12] := by
    rw [take_value _ _ 3 2 (by decide) p60]
    exact selected.2.2.2.2.2
  refine ⟨x,a,b,c,d,?_⟩
  exact {
    later61 := ⟨y,e,f,g,h,later⟩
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
    selection := rule
    carry59_one := selected.2.1
    prefix59_two := p59two
    prefix60_two := p60two
    third59_values := values59
    third60_values := values60
    third57_values := cover.1
    second61_values := cover.2
  }

theorem caps_phase57_seven_selected_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 2=[8,7]) :
    (rows.getD (base+57) []).getD 2 0∈[0,4] ∧
    (rows.getD (base+61) []).getD 1 0∈[6,8] := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase57_seven_third_profile width rows hc base hb hentry
  exact ⟨by simpa only [p.third57_eq] using p.third57_values,p.second61_values⟩

theorem caps_phase59_60_seven_prefixes
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 2=[8,7]) :
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 3=1 ∧
    (rows.getD (base+59) []).take 2=[15,12] ∧
    (rows.getD (base+60) []).take 2=[11,5] ∧
    (rows.getD (base+59) []).getD 2 0∈[4,5] ∧
    (rows.getD (base+60) []).getD 2 0∈[10,12] := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase57_seven_third_profile width rows hc base hb hentry
  exact ⟨p.carry59_eq.symm.trans p.carry59_one,p.prefix59_two,p.prefix60_two,
    p.third59_values,p.third60_values⟩

theorem caps_phase57_seven_correlated_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 2=[8,7]) :
    Selection ((rows.getD (base+57) []).getD 2 0)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3)
      (highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 3)
      ((rows.getD (base+61) []).getD 1 0) := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase57_seven_third_profile width rows hc base hb hentry
  simpa only [p.third57_eq,p.carry57_eq,p.carry58_eq] using p.selection

#print axioms caps_phase57_seven_third_profile
#print axioms caps_phase57_seven_selected_values
#print axioms caps_phase59_60_seven_prefixes
#print axioms caps_phase57_seven_correlated_selection
end W20ScalarT240.Terminal57SevenThird
