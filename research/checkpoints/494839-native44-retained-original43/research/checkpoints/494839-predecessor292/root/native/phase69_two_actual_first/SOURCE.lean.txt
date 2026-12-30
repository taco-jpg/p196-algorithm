import P196.W20ScalarT240.Terminal69TwoAlgebra
import P196.W20ScalarT240.Terminal65TwoActual

namespace W20ScalarT240.Terminal69Two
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤73) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤72) :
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
    (s : Nat) (hs : s≤72) (k : Nat) (hk : 0<k) (hkw : k≤width)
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

private theorem head_domains (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    headDomain (base+69)=[12] ∧ headDomain (base+70)=[5] ∧
    headDomain (base+71)=[13] ∧ headDomain (base+72)=[7] ∧
    headDomain (base+73)=[11] := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem actual_heads (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+69) []).getD 0 0=12 ∧
    (rows.getD (base+70) []).getD 0 0=5 ∧
    (rows.getD (base+71) []).getD 0 0=13 ∧
    (rows.getD (base+72) []).getD 0 0=7 ∧
    (rows.getD (base+73) []).getD 0 0=11 := by
  have domains := head_domains base hb
  have h69 := caps_head_domain width rows hc (base+69) (phase_lt base 69 hb (by decide))
  have h70 := caps_head_domain width rows hc (base+70) (phase_lt base 70 hb (by decide))
  have h71 := caps_head_domain width rows hc (base+71) (phase_lt base 71 hb (by decide))
  have h72 := caps_head_domain width rows hc (base+72) (phase_lt base 72 hb (by decide))
  have h73 := caps_head_domain width rows hc (base+73) (phase_lt base 73 hb (by decide))
  rw [domains.1] at h69
  rw [domains.2.1] at h70
  rw [domains.2.2.1] at h71
  rw [domains.2.2.2.1] at h72
  rw [domains.2.2.2.2] at h73
  exact ⟨by simpa only [headDigit,List.mem_singleton] using h69,
    by simpa only [headDigit,List.mem_singleton] using h70,
    by simpa only [headDigit,List.mem_singleton] using h71,
    by simpa only [headDigit,List.mem_singleton] using h72,
    by simpa only [headDigit,List.mem_singleton] using h73⟩

private theorem selection_equations (y a z : Nat) (h : Selection y a z) :
    y=10+4*a ∧ z=1+9*a := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide

/-- The accepted65 history and all four69..72 suffixes use the same
original rows and base. The phase70 and72 cuts remain independent. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 19) (a b c d : Fin 2) : Prop where
  earlier65 : ∃ v : Fin 19, ∃ e f g h : Fin 2,
    Terminal65Two.ActualProfile rows base v e f g h
  second69_eq : y.val=(rows.getD (base+69) []).getD 1 0
  carry69_eq : a.val=highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2
  carry70_eq : b.val=highCarryAt (rows.getD (base+70) []) (scalarCarry (base+70)) 2
  carry71_eq : c.val=highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 2
  carry72_eq : d.val=highCarryAt (rows.getD (base+72) []) (scalarCarry (base+72)) 2
  prefix69 : (rows.getD (base+69) []).take 2=[12,y.val]
  prefix70 : (rows.getD (base+70) []).take 2=row70 y a
  prefix71 : (rows.getD (base+71) []).take 2=row71 y a b
  prefix72 : (rows.getD (base+72) []).take 2=row72 y a b c
  prefix73 : (rows.getD (base+73) []).take 1=row73 y a b c d
  selection : Selection y.val a.val ((rows.getD (base+70) []).getD 1 0)
  carry71_zero : c.val=0
  prefix71_six : (rows.getD (base+71) []).take 2=[13,6]
  prefix72_thirteen : (rows.getD (base+72) []).take 2=[7,13]
  prefix73_eleven : (rows.getD (base+73) []).take 1=[11]

theorem caps_phase69_two_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ y : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base y a b c d := by
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤5) (caps_width_five width rows hc)
  obtain ⟨v,E,F,G,H,prior⟩ := Terminal65Two.caps_phase65_two_profile width rows hc base hb
  have heads := actual_heads width rows hc base hb
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc _ (phase_lt base 69 hb (by decide)))
  let y0 := (rows.getD (base+69) []).getD 1 0
  have p69raw : (rows.getD (base+69) []).take 2=[12,y0] := by
    have p := two_prefix (rows.getD (base+69) []) (by rw [ports69.1]; exact hw2)
    simpa only [heads.1] using p
  have yb : y0≤18 := ports69.2.2.1 y0
    (List.mem_of_mem_take (by rw [p69raw]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have p69 : (rows.getD (base+69) []).take 2=[12,y.val] := p69raw
  obtain ⟨a,acut,e69⟩ := actual_forward width rows hc base hb
    69 (by decide) 2 (by decide) hw2 2 (by decide)
  have p70 : (rows.getD (base+70) []).take 2=row70 y a := by
    change (rows.getD (base+70) []).take 2=
      (step 69 ((rows.getD (base+69) []).take 2) a.val).take 2 at e69
    simpa only [p69,row70] using e69
  obtain ⟨b,bcut,e70⟩ := actual_forward width rows hc base hb
    70 (by decide) 2 (by decide) hw2 2 (by decide)
  have p71 : (rows.getD (base+71) []).take 2=row71 y a b := by
    change (rows.getD (base+71) []).take 2=
      (step 70 ((rows.getD (base+70) []).take 2) b.val).take 2 at e70
    simpa only [p70,row71] using e70
  obtain ⟨c,ccut,e71⟩ := actual_forward width rows hc base hb
    71 (by decide) 2 (by decide) hw2 2 (by decide)
  have p72 : (rows.getD (base+72) []).take 2=row72 y a b c := by
    change (rows.getD (base+72) []).take 2=
      (step 71 ((rows.getD (base+71) []).take 2) c.val).take 2 at e71
    simpa only [p71,row72] using e71
  obtain ⟨d,dcut,e72⟩ := actual_forward width rows hc base hb
    72 (by decide) 2 (by decide) hw2 1 (by decide)
  have p73 : (rows.getD (base+73) []).take 1=row73 y a b c d := by
    change (rows.getD (base+73) []).take 1=
      (step 72 ((rows.getD (base+72) []).take 2) d.val).take 1 at e72
    simpa only [p72,row73] using e72
  have gate70 : (row70 y a).getD 0 0=5 :=
    (take_value _ _ 2 0 (by decide) p70).symm.trans heads.2.1
  have gate71 : (row71 y a b).getD 0 0=13 :=
    (take_value _ _ 2 0 (by decide) p71).symm.trans heads.2.2.1
  have gate72 : (row72 y a b c).getD 0 0=7 :=
    (take_value _ _ 2 0 (by decide) p72).symm.trans heads.2.2.2.1
  have gate73 : (row73 y a b c d).getD 0 0=11 :=
    (take_value _ _ 1 0 (by decide) p73).symm.trans heads.2.2.2.2
  have selected := certificate y a b c d gate70 gate71 gate72 gate73
  have rule : Selection y.val a.val ((rows.getD (base+70) []).getD 1 0) := by
    rw [take_value _ _ 2 1 (by decide) p70]
    exact selected.1
  refine ⟨y,a,b,c,d,?_⟩
  exact {
    earlier65 := ⟨v,E,F,G,H,prior⟩
    second69_eq := rfl
    carry69_eq := acut
    carry70_eq := bcut
    carry71_eq := ccut
    carry72_eq := dcut
    prefix69 := p69
    prefix70 := p70
    prefix71 := p71
    prefix72 := p72
    prefix73 := p73
    selection := rule
    carry71_zero := selected.2.1
    prefix71_six := p71.trans selected.2.2.1
    prefix72_thirteen := p72.trans selected.2.2.2.1
    prefix73_eleven := p73.trans selected.2.2.2.2
  }

theorem caps_phase69_second_carry_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    Selection ((rows.getD (base+69) []).getD 1 0)
      (highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2)
      ((rows.getD (base+70) []).getD 1 0) := by
  obtain ⟨y,a,b,c,d,p⟩ := caps_phase69_two_profile width rows hc base hb
  simpa only [p.second69_eq,p.carry69_eq] using p.selection

theorem caps_phase69_second_carry_equations
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+69) []).getD 1 0=
      10+4*highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2 ∧
    (rows.getD (base+70) []).getD 1 0=
      1+9*highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2 := by
  obtain ⟨y,a,b,c,d,p⟩ := caps_phase69_two_profile width rows hc base hb
  have h := selection_equations y.val a.val
    ((rows.getD (base+70) []).getD 1 0) p.selection
  simpa only [p.second69_eq,p.carry69_eq] using h

theorem caps_phase69_second_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+69) []).getD 1 0∈[10,14] ∧
    (rows.getD (base+70) []).getD 1 0∈[1,10] := by
  obtain ⟨y,a,b,c,d,p⟩ := caps_phase69_two_profile width rows hc base hb
  have h := selected_values y.val a.val ((rows.getD (base+70) []).getD 1 0) p.selection
  simpa only [p.second69_eq] using h

theorem caps_phase71_two_selected
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+71) []).take 2=[13,6] ∧
    highCarryAt (rows.getD (base+71) []) (scalarCarry (base+71)) 2=0 ∧
    (rows.getD (base+72) []).take 2=[7,13] := by
  obtain ⟨y,a,b,c,d,p⟩ := caps_phase69_two_profile width rows hc base hb
  exact ⟨p.prefix71_six,p.carry71_eq.symm.trans p.carry71_zero,p.prefix72_thirteen⟩

#print axioms caps_phase69_two_profile
#print axioms caps_phase69_second_carry_selection
#print axioms caps_phase69_second_carry_equations
#print axioms caps_phase69_second_values
#print axioms caps_phase71_two_selected
end W20ScalarT240.Terminal69Two
