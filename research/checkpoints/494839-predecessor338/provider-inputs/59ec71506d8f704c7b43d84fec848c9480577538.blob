import P196.W20ScalarT240.Terminal65ThirdAlgebra
import P196.W20ScalarT240.Terminal69TwoActual

namespace W20ScalarT240.Terminal65Third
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

private theorem fifteen_target (y z a b c v : Nat)
    (h : Selection y z a b c v) (hy : y=15) : v=14 := by
  subst y
  simp [Selection] at h
  rcases h with ⟨_,_,_,hv⟩ | ⟨_,_,_,_,hv⟩ <;> exact hv

private theorem fourteen_carry (e : Nat) (h : 14=10+4*e) : e=1 := by
  omega

/-- Both accepted histories and every new cut3 inlet refer to the same
rows and base. The old cut2 witnesses are retained separately. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (y z : Fin 19) (a b c d : Fin 2) : Prop where
  earlier65 : ∃ A B C D : Fin 2, Terminal65Two.ActualProfile rows base y A B C D
  later69 : ∃ v : Fin 19, ∃ E F G H : Fin 2,
    Terminal69Two.ActualProfile rows base v E F G H
  second65_eq : y.val=(rows.getD (base+65) []).getD 1 0
  third65_eq : z.val=(rows.getD (base+65) []).getD 2 0
  carry65_eq : a.val=highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 3
  carry66_eq : b.val=highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 3
  carry67_eq : c.val=highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 3
  carry68_eq : d.val=highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 3
  prefix65 : (rows.getD (base+65) []).take 3=[5,y.val,z.val]
  prefix66 : (rows.getD (base+66) []).take 3=row66 y.val z a
  prefix67 : (rows.getD (base+67) []).take 3=row67 y.val z a b
  prefix68 : (rows.getD (base+68) []).take 3=row68 y.val z a b c
  prefix69 : (rows.getD (base+69) []).take 2=row69 y.val z a b c d
  cut65_link : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2=
    (z.val+a.val)/10
  cut66_link : highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 2=
    ((row66 y.val z a).getD 2 0+b.val)/10
  cut67_link : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 2=
    ((row67 y.val z a b).getD 2 0+c.val)/10
  cut68_link : highCarryAt (rows.getD (base+68) []) (scalarCarry (base+68)) 2=
    ((row68 y.val z a b c).getD 2 0+d.val)/10
  selection : Selection y.val z.val a.val b.val c.val
    ((rows.getD (base+69) []).getD 1 0)
  source_selection : SourceSelection y.val
    (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2)

theorem caps_phase65_third_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ y z : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base y z a b c d := by
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  obtain ⟨v,E,F,G,H,later⟩ := Terminal69Two.caps_phase69_two_profile
    width rows hc base hb
  obtain ⟨y,A,B,C,D,prior⟩ := later.earlier65
  have hy := Terminal65Two.selected_values y.val A.val prior.selection
  have heads := actual_heads width rows hc base hb
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  let z0 := (rows.getD (base+65) []).getD 2 0
  have p65raw : (rows.getD (base+65) []).take 3=[5,y.val,z0] := by
    calc
      _ = (rows.getD (base+65) []).take 2 ++ [z0] :=
        take_succ_getD _ 2 (by
          rw [ports65.1]
          exact Nat.lt_of_lt_of_le (by decide : 2<3) hw3)
      _ = [5,y.val,z0] := congrArg (fun q : List Nat => q ++ [z0]) prior.prefix65
  have zb : z0≤18 := ports65.2.2.1 z0
    (List.mem_of_mem_take (by rw [p65raw]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have p65 : (rows.getD (base+65) []).take 3=[5,y.val,z.val] := p65raw
  obtain ⟨a,acut,e65⟩ := actual_forward width rows hc base hb
    65 (by decide) 3 (by decide) hw3 3 (by decide)
  have p66 : (rows.getD (base+66) []).take 3=row66 y.val z a := by
    change (rows.getD (base+66) []).take 3=
      (step 65 ((rows.getD (base+65) []).take 3) a.val).take 3 at e65
    simpa only [p65,row66] using e65
  obtain ⟨b,bcut,e66⟩ := actual_forward width rows hc base hb
    66 (by decide) 3 (by decide) hw3 3 (by decide)
  have p67 : (rows.getD (base+67) []).take 3=row67 y.val z a b := by
    change (rows.getD (base+67) []).take 3=
      (step 66 ((rows.getD (base+66) []).take 3) b.val).take 3 at e66
    simpa only [p66,row67] using e66
  obtain ⟨c,ccut,e67⟩ := actual_forward width rows hc base hb
    67 (by decide) 3 (by decide) hw3 3 (by decide)
  have p68 : (rows.getD (base+68) []).take 3=row68 y.val z a b c := by
    change (rows.getD (base+68) []).take 3=
      (step 67 ((rows.getD (base+67) []).take 3) c.val).take 3 at e67
    simpa only [p67,row68] using e67
  obtain ⟨d,dcut,e68⟩ := actual_forward width rows hc base hb
    68 (by decide) 3 (by decide) hw3 2 (by decide)
  have p69 : (rows.getD (base+69) []).take 2=row69 y.val z a b c d := by
    change (rows.getD (base+69) []).take 2=
      (step 68 ((rows.getD (base+68) []).take 3) d.val).take 2 at e68
    simpa only [p68,row69] using e68
  have cut65 : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2=
      (z.val+a.val)/10 :=
    actual_cut2 width rows hc _ (phase_lt base 65 hb (by decide))
      hw3 [5,y.val,z.val] p65 a acut
  have cut66 := actual_cut2 width rows hc _ (phase_lt base 66 hb (by decide))
    hw3 (row66 y.val z a) p66 b bcut
  have cut67 := actual_cut2 width rows hc _ (phase_lt base 67 hb (by decide))
    hw3 (row67 y.val z a b) p67 c ccut
  have cut68 := actual_cut2 width rows hc _ (phase_lt base 68 hb (by decide))
    hw3 (row68 y.val z a b c) p68 d dcut
  have alink := prior.carry65_eq.trans cut65
  have clink := prior.carry67_eq.trans cut67
  have dlink := prior.carry68_eq.trans cut68
  have gateSource : Terminal65Two.Selection y.val ((z.val+a.val)/10) := by
    simpa only [alink] using prior.selection
  have value67 : (rows.getD (base+67) []).getD 1 0=
      (row67 y.val z a b).getD 1 0 := take_value _ _ 3 1 (by decide) p67
  have value68 : (rows.getD (base+68) []).getD 1 0=
      (row68 y.val z a b c).getD 1 0 := take_value _ _ 3 1 (by decide) p68
  have value69 : (rows.getD (base+69) []).getD 1 0=
      (row69 y.val z a b c d).getD 1 0 := take_value _ _ 2 1 (by decide) p69
  have gateMiddle : Terminal65Two.MiddleSelection ((row67 y.val z a b).getD 1 0)
      (((row67 y.val z a b).getD 2 0+c.val)/10)
      (((row68 y.val z a b c).getD 2 0+d.val)/10) := by
    simpa only [value67,clink,dlink] using prior.middle_selection
  have gateLast : Terminal65Two.LastSelection ((row68 y.val z a b c).getD 1 0)
      (((row68 y.val z a b c).getD 2 0+d.val)/10) := by
    simpa only [value68,dlink] using prior.last_selection
  have futureValues := Terminal69Two.selected_values v.val E.val
    ((rows.getD (base+70) []).getD 1 0) later.selection
  have gateValues : (row69 y.val z a b c d).getD 1 0∈[10,14] := by
    simpa only [later.second69_eq,value69] using futureValues.1
  have gate66 : (row66 y.val z a).getD 0 0=11 :=
    (take_value _ _ 3 0 (by decide) p66).symm.trans heads.2.1
  have gate67 : (row67 y.val z a b).getD 0 0=11 :=
    (take_value _ _ 3 0 (by decide) p67).symm.trans heads.2.2.1
  have gate68 : (row68 y.val z a b c).getD 0 0=3 :=
    (take_value _ _ 3 0 (by decide) p68).symm.trans heads.2.2.2.1
  have gate69 : (row69 y.val z a b c d).getD 0 0=12 :=
    (take_value _ _ 2 0 (by decide) p69).symm.trans heads.2.2.2.2
  have selected := certificate y.val z a b c d hy gateSource
    gate66 gate67 gate68 gate69 gateMiddle gateLast gateValues
  have rule : Selection y.val z.val a.val b.val c.val
      ((rows.getD (base+69) []).getD 1 0) := by
    rw [value69]
    exact selected
  have sourceRule : SourceSelection y.val
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2) := by
    rw [cut65]
    exact selected_source_cut y.val z.val a.val b.val c.val
      ((rows.getD (base+69) []).getD 1 0) rule
  refine ⟨y,z,a,b,c,d,?_⟩
  exact {
    earlier65 := ⟨A,B,C,D,prior⟩
    later69 := ⟨v,E,F,G,H,later⟩
    second65_eq := prior.second65_eq
    third65_eq := rfl
    carry65_eq := acut
    carry66_eq := bcut
    carry67_eq := ccut
    carry68_eq := dcut
    prefix65 := p65
    prefix66 := p66
    prefix67 := p67
    prefix68 := p68
    prefix69 := p69
    cut65_link := cut65
    cut66_link := cut66
    cut67_link := cut67
    cut68_link := cut68
    selection := rule
    source_selection := sourceRule
  }

theorem caps_phase65_third_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    Selection ((rows.getD (base+65) []).getD 1 0)
      ((rows.getD (base+65) []).getD 2 0)
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 3)
      (highCarryAt (rows.getD (base+66) []) (scalarCarry (base+66)) 3)
      (highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 3)
      ((rows.getD (base+69) []).getD 1 0) := by
  obtain ⟨y,z,a,b,c,d,p⟩ := caps_phase65_third_profile width rows hc base hb
  simpa only [p.second65_eq,p.third65_eq,p.carry65_eq,p.carry66_eq,p.carry67_eq]
    using p.selection

theorem caps_phase65_source_cut_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    SourceSelection ((rows.getD (base+65) []).getD 1 0)
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 2) := by
  obtain ⟨y,z,a,b,c,d,p⟩ := caps_phase65_third_profile width rows hc base hb
  simpa only [p.second65_eq] using p.source_selection

theorem caps_phase65_third_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ThirdValues ((rows.getD (base+65) []).getD 1 0)
      ((rows.getD (base+65) []).getD 2 0) := by
  obtain ⟨y,z,a,b,c,d,p⟩ := caps_phase65_third_profile width rows hc base hb
  have values := selected_thirds y.val z.val a.val b.val c.val
    ((rows.getD (base+69) []).getD 1 0) p.selection
  simpa only [p.second65_eq,p.third65_eq] using values

theorem caps_phase65_fifteen_later_fourteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hy : (rows.getD (base+65) []).getD 1 0=15) :
    (rows.getD (base+69) []).getD 1 0=14 ∧
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2=1 := by
  have rule := caps_phase65_third_selection width rows hc base hb
  have target := fifteen_target _ _ _ _ _ _ rule hy
  have equation := (Terminal69Two.caps_phase69_second_carry_equations
    width rows hc base hb).1
  rw [target] at equation
  exact ⟨target,fourteen_carry _ equation⟩

#print axioms caps_phase65_third_profile
#print axioms caps_phase65_third_selection
#print axioms caps_phase65_source_cut_selection
#print axioms caps_phase65_third_values
#print axioms caps_phase65_fifteen_later_fourteen
end W20ScalarT240.Terminal65Third
