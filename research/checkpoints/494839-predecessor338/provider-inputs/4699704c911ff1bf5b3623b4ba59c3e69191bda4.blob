import P196.W20ScalarT240.Terminal65TwoAlgebra
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal65Two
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

/-- Only the exterior checker is transported; the omitted suffix and scalar
inlet remain at the original time. Moving phase68 crops two cells to one. -/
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

private theorem head_domains (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    headDomain (base+65)=[5] ∧ headDomain (base+66)=[11] ∧
    headDomain (base+67)=[11] ∧ headDomain (base+68)=[3] ∧
    headDomain (base+69)=[12] := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem actual_heads (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+65) []).getD 0 0=5 ∧
    (rows.getD (base+66) []).getD 0 0=11 ∧
    (rows.getD (base+67) []).getD 0 0=11 ∧
    (rows.getD (base+68) []).getD 0 0=3 ∧
    (rows.getD (base+69) []).getD 0 0=12 := by
  have domains := head_domains base hb
  have h65 := caps_head_domain width rows hc (base+65) (phase_lt base 65 hb (by decide))
  have h66 := caps_head_domain width rows hc (base+66) (phase_lt base 66 hb (by decide))
  have h67 := caps_head_domain width rows hc (base+67) (phase_lt base 67 hb (by decide))
  have h68 := caps_head_domain width rows hc (base+68) (phase_lt base 68 hb (by decide))
  have h69 := caps_head_domain width rows hc (base+69) (phase_lt base 69 hb (by decide))
  rw [domains.1] at h65
  rw [domains.2.1] at h66
  rw [domains.2.2.1] at h67
  rw [domains.2.2.2.1] at h68
  rw [domains.2.2.2.2] at h69
  exact ⟨by simpa only [headDigit,List.mem_singleton] using h65,
    by simpa only [headDigit,List.mem_singleton] using h66,
    by simpa only [headDigit,List.mem_singleton] using h67,
    by simpa only [headDigit,List.mem_singleton] using h68,
    by simpa only [headDigit,List.mem_singleton] using h69⟩

private theorem two_prefix (q : List Nat) (hq : 2≤q.length) :
    q.take 2=[q.getD 0 0,q.getD 1 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys => rfl

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

/-- The four omitted suffixes are bound separately to the original65..68
rows. The phase66 bit is retained even when the selected images ignore it. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d : Fin 2) : Prop where
  second65_eq : y.val=(rows.getD (base+65) []).getD 1 0
  carry65_eq : a.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2
  carry66_eq : b.val=highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 2
  carry67_eq : c.val=highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 2
  carry68_eq : d.val=highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 2
  prefix65 : (rows.getD (base+65) []).take 2=[5,y.val]
  prefix66 : (rows.getD (base+66) []).take 2=row66 y a
  prefix67 : (rows.getD (base+67) []).take 2=row67 y a b
  prefix68 : (rows.getD (base+68) []).take 2=row68 y a b c
  prefix69 : (rows.getD (base+69) []).take 1=row69 y a b c d
  selection : Selection y.val a.val
  middle_selection : MiddleSelection
    ((rows.getD (base+67) []).getD 1 0) c.val d.val
  last_selection : LastSelection ((rows.getD (base+68) []).getD 1 0) d.val
  prefix69_twelve : (rows.getD (base+69) []).take 1=[12]

theorem caps_phase65_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ y : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base y a b c d := by
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤5) (caps_width_five width rows hc)
  have heads := actual_heads width rows hc base hb
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  let y0 := (rows.getD (base+65) []).getD 1 0
  have p65raw : (rows.getD (base+65) []).take 2=[5,y0] := by
    have p := two_prefix (rows.getD (base+65) []) (by rw [ports65.1]; exact hw2)
    simpa only [heads.1] using p
  have yb : y0≤18 := ports65.2.2.1 y0
    (List.mem_of_mem_take (by rw [p65raw]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have p65 : (rows.getD (base+65) []).take 2=[5,y.val] := p65raw
  obtain ⟨a,acut,e65⟩ := actual_forward width rows hc base hb
    65 (by decide) 2 (by decide) hw2 2 (by decide)
  have p66 : (rows.getD (base+66) []).take 2=row66 y a := by
    change (rows.getD (base+66) []).take 2=
      (step 65 ((rows.getD (base+65) []).take 2) a.val).take 2 at e65
    simpa only [p65,row66] using e65
  obtain ⟨b,bcut,e66⟩ := actual_forward width rows hc base hb
    66 (by decide) 2 (by decide) hw2 2 (by decide)
  have p67 : (rows.getD (base+67) []).take 2=row67 y a b := by
    change (rows.getD (base+67) []).take 2=
      (step 66 ((rows.getD (base+66) []).take 2) b.val).take 2 at e66
    simpa only [p66,row67] using e66
  obtain ⟨c,ccut,e67⟩ := actual_forward width rows hc base hb
    67 (by decide) 2 (by decide) hw2 2 (by decide)
  have p68 : (rows.getD (base+68) []).take 2=row68 y a b c := by
    change (rows.getD (base+68) []).take 2=
      (step 67 ((rows.getD (base+67) []).take 2) c.val).take 2 at e67
    simpa only [p67,row68] using e67
  obtain ⟨d,dcut,e68⟩ := actual_forward width rows hc base hb
    68 (by decide) 2 (by decide) hw2 1 (by decide)
  have p69 : (rows.getD (base+69) []).take 1=row69 y a b c d := by
    change (rows.getD (base+69) []).take 1=
      (step 68 ((rows.getD (base+68) []).take 2) d.val).take 1 at e68
    simpa only [p68,row69] using e68
  have gate66 : (row66 y a).getD 0 0=11 :=
    (take_value _ _ 2 0 (by decide) p66).symm.trans heads.2.1
  have gate67 : (row67 y a b).getD 0 0=11 :=
    (take_value _ _ 2 0 (by decide) p67).symm.trans heads.2.2.1
  have gate68 : (row68 y a b c).getD 0 0=3 :=
    (take_value _ _ 2 0 (by decide) p68).symm.trans heads.2.2.2.1
  have gate69 : (row69 y a b c d).getD 0 0=12 :=
    (take_value _ _ 1 0 (by decide) p69).symm.trans heads.2.2.2.2
  have selected := certificate y a b c d gate66 gate67 gate68 gate69
  have middle : MiddleSelection ((rows.getD (base+67) []).getD 1 0) c.val d.val := by
    rw [take_value _ _ 2 1 (by decide) p67]
    exact selected.2.1
  have last : LastSelection ((rows.getD (base+68) []).getD 1 0) d.val := by
    rw [take_value _ _ 2 1 (by decide) p68]
    exact selected.2.2.1
  refine ⟨y,a,b,c,d,?_⟩
  exact {
    second65_eq := rfl
    carry65_eq := acut
    carry66_eq := bcut
    carry67_eq := ccut
    carry68_eq := dcut
    prefix65 := p65
    prefix66 := p66
    prefix67 := p67
    prefix68 := p68
    prefix69 := p69
    selection := selected.1
    middle_selection := middle
    last_selection := last
    prefix69_twelve := p69.trans selected.2.2.2
  }

theorem caps_phase65_second_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+65) []).getD 1 0∈[11,13,15,17,18] := by
  obtain ⟨y,a,b,c,d,p⟩ := caps_phase65_two_profile width rows hc base hb
  have h := selected_values y.val a.val p.selection
  simpa only [p.second65_eq] using h

theorem caps_phase65_second_carry_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    Selection ((rows.getD (base+65) []).getD 1 0)
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2) := by
  obtain ⟨y,a,b,c,d,p⟩ := caps_phase65_two_profile width rows hc base hb
  simpa only [p.second65_eq,p.carry65_eq] using p.selection

theorem caps_phase67_middle_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    MiddleSelection ((rows.getD (base+67) []).getD 1 0)
      (highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 2)
      (highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 2) := by
  obtain ⟨y,a,b,c,d,p⟩ := caps_phase65_two_profile width rows hc base hb
  simpa only [p.carry67_eq,p.carry68_eq] using p.middle_selection

theorem caps_phase68_last_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    LastSelection ((rows.getD (base+68) []).getD 1 0)
      (highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 2) := by
  obtain ⟨y,a,b,c,d,p⟩ := caps_phase65_two_profile width rows hc base hb
  simpa only [p.carry68_eq] using p.last_selection

#print axioms caps_phase65_two_profile
#print axioms caps_phase65_second_values
#print axioms caps_phase65_second_carry_selection
#print axioms caps_phase67_middle_selection
#print axioms caps_phase68_last_selection
end W20ScalarT240.Terminal65Two
