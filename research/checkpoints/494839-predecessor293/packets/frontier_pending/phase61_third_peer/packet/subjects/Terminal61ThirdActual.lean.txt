import P196.W20ScalarT240.Terminal61ThirdAlgebra
import P196.W20ScalarT240.Terminal61TwoActual
import P196.W20ScalarT240.Terminal65TwoActual

namespace W20ScalarT240.Terminal61Third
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

private theorem head_domains (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    headDomain (base+61)=[7] ∧ headDomain (base+62)=[15] ∧
    headDomain (base+63)=[7] ∧ headDomain (base+64)=[15] ∧
    headDomain (base+65)=[5] := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem actual_heads (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+61) []).getD 0 0=7 ∧
    (rows.getD (base+62) []).getD 0 0=15 ∧
    (rows.getD (base+63) []).getD 0 0=7 ∧
    (rows.getD (base+64) []).getD 0 0=15 ∧
    (rows.getD (base+65) []).getD 0 0=5 := by
  have domains := head_domains base hb
  have h61 := caps_head_domain width rows hc (base+61) (phase_lt base 61 hb (by decide))
  have h62 := caps_head_domain width rows hc (base+62) (phase_lt base 62 hb (by decide))
  have h63 := caps_head_domain width rows hc (base+63) (phase_lt base 63 hb (by decide))
  have h64 := caps_head_domain width rows hc (base+64) (phase_lt base 64 hb (by decide))
  have h65 := caps_head_domain width rows hc (base+65) (phase_lt base 65 hb (by decide))
  rw [domains.1] at h61
  rw [domains.2.1] at h62
  rw [domains.2.2.1] at h63
  rw [domains.2.2.2.1] at h64
  rw [domains.2.2.2.2] at h65
  exact ⟨by simpa only [headDigit,List.mem_singleton] using h61,
    by simpa only [headDigit,List.mem_singleton] using h62,
    by simpa only [headDigit,List.mem_singleton] using h63,
    by simpa only [headDigit,List.mem_singleton] using h64,
    by simpa only [headDigit,List.mem_singleton] using h65⟩

private theorem three_prefix (q : List Nat) (hq : 3≤q.length) :
    q.take 3=[q.getD 0 0,q.getD 1 0,q.getD 2 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs => rfl

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

/-- The complete prior61 and later65 cut2 profiles are retained with the
four distinct actual cut3 witnesses of this same-row propagation. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (y z : Fin 19) (a b c d : Fin 2) : Prop where
  earlier61 : ∃ e f g h : Fin 2,
    Terminal61Two.ActualProfile rows base y e f g h
  later65 : ∃ v : Fin 19, ∃ e f g h : Fin 2,
    Terminal65Two.ActualProfile rows base v e f g h
  second61_eq : y.val=(rows.getD (base+61) []).getD 1 0
  third61_eq : z.val=(rows.getD (base+61) []).getD 2 0
  carry61_eq : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3
  carry62_eq : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 3
  carry63_eq : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3
  carry64_eq : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3
  prefix61 : (rows.getD (base+61) []).take 3=[7,y.val,z.val]
  prefix62 : (rows.getD (base+62) []).take 3=row62 y.val z a
  prefix63 : (rows.getD (base+63) []).take 3=row63 y.val z a b
  prefix64 : (rows.getD (base+64) []).take 3=row64 y.val z a b c
  prefix65 : (rows.getD (base+65) []).take 2=row65 y.val z a b c d
  source_inlet_link :
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 2=
      (z.val+a.val)/10
  cut63_link : ((row63 y.val z a b).getD 2 0+c.val)/10=1
  cut64_link : ((row64 y.val z a b c).getD 2 0+d.val)/10=0
  selection : Selection y.val z.val a.val
    ((rows.getD (base+65) []).getD 1 0)

theorem caps_phase61_third_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ y z : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base y z a b c d := by
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  obtain ⟨y,e,f,g,h,prior⟩ := Terminal61Two.caps_phase61_two_profile width rows hc base hb
  obtain ⟨v,E,F,G,H,later⟩ := Terminal65Two.caps_phase65_two_profile width rows hc base hb
  have heads := actual_heads width rows hc base hb
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  have len61 : 2<(rows.getD (base+61) []).length := by
    rw [ports61.1]
    exact Nat.lt_of_lt_of_le (by decide : 2<3) hw3
  have head61 : (rows.getD (base+61) []).getD 0 0=7 :=
    take_value _ _ 2 0 (by decide) prior.prefix61
  have second61 : (rows.getD (base+61) []).getD 1 0=y.val := prior.second61_eq.symm
  let z0 := (rows.getD (base+61) []).getD 2 0
  have p61raw : (rows.getD (base+61) []).take 3=[7,y.val,z0] := by
    have p := three_prefix (rows.getD (base+61) []) (by rw [ports61.1]; exact hw3)
    simpa only [head61,second61] using p
  have zb : z0≤18 := ports61.2.2.1 z0
    (List.mem_of_mem_take (by rw [p61raw]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have z_eq : z.val=(rows.getD (base+61) []).getD 2 0 := rfl
  have p61 : (rows.getD (base+61) []).take 3=[7,y.val,z.val] := p61raw
  obtain ⟨a,acut,e61⟩ := actual_forward width rows hc base hb
    61 (by decide) 3 (by decide) hw3 3 (by decide)
  have p62 : (rows.getD (base+62) []).take 3=row62 y.val z a := by
    change (rows.getD (base+62) []).take 3=
      (step 61 ((rows.getD (base+61) []).take 3) a.val).take 3 at e61
    simpa only [p61,row62] using e61
  obtain ⟨b,bcut,e62⟩ := actual_forward width rows hc base hb
    62 (by decide) 3 (by decide) hw3 3 (by decide)
  have p63 : (rows.getD (base+63) []).take 3=row63 y.val z a b := by
    change (rows.getD (base+63) []).take 3=
      (step 62 ((rows.getD (base+62) []).take 3) b.val).take 3 at e62
    simpa only [p62,row63] using e62
  obtain ⟨c,ccut,e63⟩ := actual_forward width rows hc base hb
    63 (by decide) 3 (by decide) hw3 3 (by decide)
  have p64 : (rows.getD (base+64) []).take 3=row64 y.val z a b c := by
    change (rows.getD (base+64) []).take 3=
      (step 63 ((rows.getD (base+63) []).take 3) c.val).take 3 at e63
    simpa only [p63,row64] using e63
  obtain ⟨d,dcut,e64⟩ := actual_forward width rows hc base hb
    64 (by decide) 3 (by decide) hw3 2 (by decide)
  have p65 : (rows.getD (base+65) []).take 2=row65 y.val z a b c d := by
    change (rows.getD (base+65) []).take 2=
      (step 64 ((rows.getD (base+64) []).take 3) d.val).take 2 at e64
    simpa only [p64,row65] using e64
  have cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 2=
      (z.val+a.val)/10 := by
    calc
      highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 2 =
          ((rows.getD (base+61) []).getD 2 0+
            highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)/10 :=
        highCarryAt_eq _ _ 2 len61
      _ = (z.val+a.val)/10 := by rw [←z_eq,←acut]
  have inlet61 : e.val=(z.val+a.val)/10 := prior.carry61_eq.trans cut61
  have gate61 : Terminal61Two.Selection y.val ((z.val+a.val)/10) := by
    simpa only [inlet61] using prior.selection
  have gate62 : (row62 y.val z a).getD 0 0=15 :=
    (take_value _ _ 3 0 (by decide) p62).symm.trans heads.2.1
  have gate63 : (row63 y.val z a b).getD 0 0=7 :=
    (take_value _ _ 3 0 (by decide) p63).symm.trans heads.2.2.1
  have gate64 : (row64 y.val z a b c).getD 0 0=15 :=
    (take_value _ _ 3 0 (by decide) p64).symm.trans heads.2.2.2.1
  have gate65 : (row65 y.val z a b c d).getD 0 0=5 :=
    (take_value _ _ 2 0 (by decide) p65).symm.trans heads.2.2.2.2
  have ports63 := edge_ports width (base+63) _ _
    (actual_edge width rows hc _ (phase_lt base 63 hb (by decide)))
  have len63 : 2<(rows.getD (base+63) []).length := by
    rw [ports63.1]
    exact Nat.lt_of_lt_of_le (by decide : 2<3) hw3
  have rec63 : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 2=
      ((row63 y.val z a b).getD 2 0+c.val)/10 := by
    calc
      highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 2 =
          ((rows.getD (base+63) []).getD 2 0+
            highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 3)/10 :=
        highCarryAt_eq _ _ 2 len63
      _ = ((row63 y.val z a b).getD 2 0+c.val)/10 := by
        rw [take_value _ _ 3 2 (by decide) p63,←ccut]
  have gate63cut : ((row63 y.val z a b).getD 2 0+c.val)/10=1 :=
    rec63.symm.trans (prior.carry63_eq.symm.trans prior.carry63_one)
  have ports64 := edge_ports width (base+64) _ _
    (actual_edge width rows hc _ (phase_lt base 64 hb (by decide)))
  have len64 : 2<(rows.getD (base+64) []).length := by
    rw [ports64.1]
    exact Nat.lt_of_lt_of_le (by decide : 2<3) hw3
  have rec64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 2=
      ((row64 y.val z a b c).getD 2 0+d.val)/10 := by
    calc
      highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 2 =
          ((rows.getD (base+64) []).getD 2 0+
            highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3)/10 :=
        highCarryAt_eq _ _ 2 len64
      _ = ((row64 y.val z a b c).getD 2 0+d.val)/10 := by
        rw [take_value _ _ 3 2 (by decide) p64,←dcut]
  have gate64cut : ((row64 y.val z a b c).getD 2 0+d.val)/10=0 :=
    rec64.symm.trans (prior.carry64_eq.symm.trans prior.carry64_zero)
  have actual65values : (rows.getD (base+65) []).getD 1 0∈[11,13,15,17,18] := by
    have values := Terminal65Two.selected_values v.val E.val later.selection
    simpa only [later.second65_eq] using values
  have gate65values : (row65 y.val z a b c d).getD 1 0∈[11,13,15,17,18] := by
    rw [←take_value _ _ 2 1 (by decide) p65]
    exact actual65values
  have hy := Terminal61Two.selected_values y.val e.val prior.selection
  have selected := certificate y.val z a b c d hy gate61 gate62 gate63 gate64 gate65
    gate63cut gate64cut gate65values
  have selection : Selection y.val z.val a.val ((rows.getD (base+65) []).getD 1 0) := by
    rw [take_value _ _ 2 1 (by decide) p65]
    exact selected
  refine ⟨y,z,a,b,c,d,?_⟩
  exact {
    earlier61 := ⟨e,f,g,h,prior⟩
    later65 := ⟨v,E,F,G,H,later⟩
    second61_eq := prior.second61_eq
    third61_eq := z_eq
    carry61_eq := acut
    carry62_eq := bcut
    carry63_eq := ccut
    carry64_eq := dcut
    prefix61 := p61
    prefix62 := p62
    prefix63 := p63
    prefix64 := p64
    prefix65 := p65
    source_inlet_link := cut61
    cut63_link := gate63cut
    cut64_link := gate64cut
    selection := selection
  }

theorem caps_phase61_third_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    Selection ((rows.getD (base+61) []).getD 1 0)
      ((rows.getD (base+61) []).getD 2 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 3)
      ((rows.getD (base+65) []).getD 1 0) := by
  obtain ⟨y,z,a,b,c,d,p⟩ := caps_phase61_third_profile width rows hc base hb
  simpa only [p.second61_eq,p.third61_eq,p.carry61_eq] using p.selection

theorem caps_phase61_third_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ThirdValues ((rows.getD (base+61) []).getD 1 0)
      ((rows.getD (base+61) []).getD 2 0) := by
  obtain ⟨y,z,a,b,c,d,p⟩ := caps_phase61_third_profile width rows hc base hb
  have h := selected_thirds y.val z.val a.val
    ((rows.getD (base+65) []).getD 1 0) p.selection
  simpa only [p.second61_eq,p.third61_eq] using h

#print axioms caps_phase61_third_profile
#print axioms caps_phase61_third_selection
#print axioms caps_phase61_third_values
end W20ScalarT240.Terminal61Third
