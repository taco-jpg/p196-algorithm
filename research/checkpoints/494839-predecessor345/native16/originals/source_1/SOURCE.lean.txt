import P196.W20ScalarT240.Terminal53IncomingBoundsAlgebra
import P196.W20ScalarT240.Terminal53Caps
import P196.W20ScalarT240.Terminal53FifteenReturnActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal53IncomingBounds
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

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem getD_bound (q : List Nat) (i : Nat)
    (hq : ∀ x∈q, x≤18) : q.getD i 0≤18 := by
  induction q generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact hq x (by simp)
    | succ i =>
      exact ih i (by
        intro y hy
        exact hq y (by simp only [List.mem_cons]; exact Or.inr hy))

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

/-- Structural projection of the retained seven-row52 domain. -/
private theorem source_coordinates (q : List Nat)
    (hq : q∈PrefixWindow45.Terminal53.terminalDomain 52) :
    ∃ s t : Fin 19, q=[13,s.val,t.val] ∧ Source52 s.val t.val := by
  simp only [PrefixWindow45.Terminal53.terminalDomain,
    List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨8,6,rfl,Or.inl ⟨rfl,Or.inl rfl⟩⟩
  · exact ⟨8,11,rfl,Or.inl ⟨rfl,Or.inr (Or.inl rfl)⟩⟩
  · exact ⟨8,15,rfl,Or.inl ⟨rfl,Or.inr (Or.inr rfl)⟩⟩
  · exact ⟨17,2,rfl,Or.inr ⟨rfl,Or.inl rfl⟩⟩
  · exact ⟨17,6,rfl,Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩⟩
  · exact ⟨17,11,rfl,Or.inr ⟨rfl,Or.inr (Or.inr (Or.inl rfl))⟩⟩
  · exact ⟨17,15,rfl,Or.inr ⟨rfl,Or.inr (Or.inr (Or.inr rfl))⟩⟩

private theorem extend_three (q : List Nat) (h : 5≤q.length) :
    q.take 5=q.take 3 ++ [q.getD 3 0,q.getD 4 0] := by
  have h3 : 3<q.length := Nat.lt_of_lt_of_le (by decide : 3<5) h
  have h4 : 4<q.length := Nat.lt_of_lt_of_le (by decide : 4<5) h
  rw [take_succ_getD q 4 h4,take_succ_getD q 3 h3]
  simp only [List.append_assoc,List.singleton_append]

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (s t u v : Fin 19) (d : Fin 2) : Prop where
  history : PrefixWindow45.Terminal53.TerminalOffsetProfile rows base
  source : Source52 s.val t.val
  sval : s.val=(rows.getD (base+52) []).getD 1 0
  tval : t.val=(rows.getD (base+52) []).getD 2 0
  uval : u.val=(rows.getD (base+52) []).getD 3 0
  vval : v.val=(rows.getD (base+52) []).getD 4 0
  dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5
  cut4 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 4=
    (v.val+d.val)/10
  cut3 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 3=
    Terminal53IncomingBounds.cut3 u.val v.val d.val
  q52 : (rows.getD (base+52) []).take 5=[13,s.val,t.val,u.val,v.val]
  q53 : (rows.getD (base+53) []).take 4=row53 s.val t.val u.val v.val d.val

/-- Only original caps and the allowed base are public premises.
The entire old history and the one actual moving52 edge remain attached. -/
theorem caps_phase52_incoming53_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ s t u v : Fin 19, ∃ d : Fin 2, ActualProfile rows base s t u v d := by
  have hw5 := caps_width_five width rows hc
  have ht52 := phase_lt base 52 hb (by decide)
  have he := actual_edge width rows hc (base+52) ht52
  have ports := edge_ports width (base+52) _ _ he
  have history := PrefixWindow45.Terminal53Caps.caps_offset_terminal_profile
    width rows hc base hb
  have member := history 52 (by decide) (by decide)
  change (rows.getD (base+52) []).take 3∈
    PrefixWindow45.Terminal53.terminalDomain 52 at member
  obtain ⟨s,t,triple,source⟩ := source_coordinates _ member
  let u : Fin 19 := ⟨(rows.getD (base+52) []).getD 3 0,
    Nat.lt_succ_of_le (getD_bound _ 3 ports.2.2.1)⟩
  let v : Fin 19 := ⟨(rows.getD (base+52) []).getD 4 0,
    Nat.lt_succ_of_le (getD_bound _ 4 ports.2.2.1)⟩
  have hlen5 : 5≤(rows.getD (base+52) []).length := by
    rw [ports.1]
    exact hw5
  have q52 : (rows.getD (base+52) []).take 5=[13,s.val,t.val,u.val,v.val] := by
    simpa only [triple] using (extend_three _ hlen5)
  obtain ⟨d,dcut,out⟩ := actual_forward width rows hc base hb
    52 (by decide) 5 (by decide) hw5 4 (by decide)
  have q53 : (rows.getD (base+53) []).take 4=
      row53 s.val t.val u.val v.val d.val := by
    rw [q52] at out
    exact out
  have i4 : 4<(rows.getD (base+52) []).length :=
    Nat.lt_of_lt_of_le (by decide : 4<5) hlen5
  have i3 : 3<(rows.getD (base+52) []).length :=
    Nat.lt_of_lt_of_le (by decide : 3<5) hlen5
  have h4 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 4=
      (v.val+d.val)/10 := by
    simpa only [←dcut] using
      (highCarryAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 4 i4)
  have h3 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 3=
      Terminal53IncomingBounds.cut3 u.val v.val d.val := by
    simpa only [h4,Terminal53IncomingBounds.cut3] using
      (highCarryAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 3 i3)
  refine ⟨s,t,u,v,d,{
    history := history
    source := source
    sval := ?_
    tval := ?_
    uval := rfl
    vval := rfl
    dcut := dcut
    cut4 := h4
    cut3 := h3
    q52 := q52
    q53 := q53 }⟩
  · exact (take_value _ _ 3 1 (by decide) triple).symm
  · exact (take_value _ _ 3 2 (by decide) triple).symm

private theorem crop_three (q p : List Nat) (h : q.take 4=p) :
    q.take 3=p.take 3 := by
  have small := congrArg (List.take 3) h
  simpa only [List.take_take] using small

theorem caps_phase53_five_fourth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,10,5]) :
    2≤(rows.getD (base+53) []).getD 3 0 := by
  obtain ⟨s,t,u,v,d,p⟩ := caps_phase52_incoming53_profile width rows hc base hb
  have hp := (crop_three _ _ p.q53).symm.trans hentry
  have lower := five_fourth_lower s.val t.val u.val v.val d.val p.source
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
    (Nat.le_of_lt_succ d.isLt) hp
  rw [take_value _ _ 4 3 (by decide) p.q53]
  exact lower

theorem caps_phase53_ten_fourth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,14,10]) :
    (rows.getD (base+53) []).getD 3 0≤14 := by
  obtain ⟨s,t,u,v,d,p⟩ := caps_phase52_incoming53_profile width rows hc base hb
  have hp := (crop_three _ _ p.q53).symm.trans hentry
  have upper := ten_fourth_upper s.val t.val u.val v.val d.val p.source
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
    (Nat.le_of_lt_succ d.isLt) hp
  rw [take_value _ _ 4 3 (by decide) p.q53]
  exact upper

theorem caps_phase53_fifteen_fourth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,14,15]) :
    8≤(rows.getD (base+53) []).getD 3 0 := by
  obtain ⟨s,t,u,v,d,p⟩ := caps_phase52_incoming53_profile width rows hc base hb
  have hp := (crop_three _ _ p.q53).symm.trans hentry
  have lower := fifteen_fourth_lower s.val t.val u.val v.val d.val p.source
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
    (Nat.le_of_lt_succ d.isLt) hp
  rw [take_value _ _ 4 3 (by decide) p.q53]
  exact lower

theorem caps_phase53_fifteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,14,15]) : False := by
  have lower := caps_phase53_fifteen_fourth_lower width rows hc base hb hentry
  have selected := (Terminal53FifteenReturn.caps_phase53_fifteen_selected
    width rows hc base hb hentry).1
  rcases selected with ⟨hfour,_⟩ | ⟨hfour,_⟩
  · rw [hfour] at lower
    exact (by decide : ¬ 8≤1) lower
  · rw [hfour] at lower
    exact (by decide : ¬ 8≤5) lower


private theorem extend_five (q : List Nat) (h : 7≤q.length) :
    q.take 7=q.take 5 ++ [q.getD 5 0,q.getD 6 0] := by
  have h5 : 5<q.length := Nat.lt_of_lt_of_le (by decide : 5<7) h
  have h6 : 6<q.length := Nat.lt_of_lt_of_le (by decide : 6<7) h
  rw [take_succ_getD q 6 h6,take_succ_getD q 5 h5]
  simp only [List.append_assoc,List.singleton_append]

structure ExtendedProfile (rows : List (List Nat)) (base : Nat)
    (s t u v w z : Fin 19) (f : Fin 2) : Prop where
  prior : ∃ d : Fin 2, ActualProfile rows base s t u v d ∧
    d.val=cut5wide w.val z.val f.val
  source : Source52 s.val t.val
  wval : w.val=(rows.getD (base+52) []).getD 5 0
  zval : z.val=(rows.getD (base+52) []).getD 6 0
  fcut : f.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 7
  cut6 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=
    (z.val+f.val)/10
  cut5 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5=
    cut5wide w.val z.val f.val
  q52 : (rows.getD (base+52) []).take 7=[13,s.val,t.val,u.val,v.val,w.val,z.val]
  q53 : (rows.getD (base+53) []).take 6=
    row53wide s.val t.val u.val v.val w.val z.val f.val

/-- Two further actual cells extend the same retained phase52 source.
No source52 suffix inlet is supplied by the caller. -/
theorem caps_phase52_incoming53_extended_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width) :
    ∃ s t u v w z : Fin 19, ∃ f : Fin 2,
      ExtendedProfile rows base s t u v w z f := by
  obtain ⟨s,t,u,v,d,p⟩ := caps_phase52_incoming53_profile width rows hc base hb
  have ht52 := phase_lt base 52 hb (by decide)
  have he := actual_edge width rows hc (base+52) ht52
  have ports := edge_ports width (base+52) _ _ he
  let w : Fin 19 := ⟨(rows.getD (base+52) []).getD 5 0,
    Nat.lt_succ_of_le (getD_bound _ 5 ports.2.2.1)⟩
  let z : Fin 19 := ⟨(rows.getD (base+52) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports.2.2.1)⟩
  have hlen7 : 7≤(rows.getD (base+52) []).length := by
    rw [ports.1]
    exact hw7
  have q52 : (rows.getD (base+52) []).take 7=
      [13,s.val,t.val,u.val,v.val,w.val,z.val] := by
    simpa only [p.q52] using (extend_five _ hlen7)
  obtain ⟨f,fcut,out⟩ := actual_forward width rows hc base hb
    52 (by decide) 7 (by decide) hw7 6 (by decide)
  have q53 : (rows.getD (base+53) []).take 6=
      row53wide s.val t.val u.val v.val w.val z.val f.val := by
    rw [q52] at out
    exact out
  have i6 : 6<(rows.getD (base+52) []).length :=
    Nat.lt_of_lt_of_le (by decide : 6<7) hlen7
  have i5 : 5<(rows.getD (base+52) []).length :=
    Nat.lt_of_lt_of_le (by decide : 5<7) hlen7
  have c6 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=
      (z.val+f.val)/10 := by
    simpa only [←fcut] using
      (highCarryAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 6 i6)
  have c5 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5=
      cut5wide w.val z.val f.val := by
    simpa only [c6,cut5wide] using
      (highCarryAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 5 i5)
  exact ⟨s,t,u,v,w,z,f,{
    prior := ⟨d,p,p.dcut.trans c5⟩
    source := p.source
    wval := rfl
    zval := rfl
    fcut := fcut
    cut6 := c6
    cut5 := c5
    q52 := q52
    q53 := q53 }⟩

theorem caps_phase53_five_six_two_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (hentry : (rows.getD (base+53) []).take 6=[12,10,5,6,2,4]) : False := by
  obtain ⟨s,t,u,v,w,z,f,p⟩ :=
    caps_phase52_incoming53_extended_profile width rows hc base hb hw7
  exact five_six_two_four_excluded s.val t.val u.val v.val w.val z.val f.val
    p.source (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
    (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ z.isLt)
    (Nat.le_of_lt_succ f.isLt) (p.q53.symm.trans hentry)

theorem caps_phase53_ten_eleven_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (hentry : (rows.getD (base+53) []).take 5=[12,14,10,11,1]) : False := by
  obtain ⟨s,t,u,v,w,z,f,p⟩ :=
    caps_phase52_incoming53_extended_profile width rows hc base hb hw7
  have crop : (rows.getD (base+53) []).take 5=
      (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5 := by
    simpa only [List.take_take] using congrArg (List.take 5) p.q53
  exact ten_eleven_one_excluded s.val t.val u.val v.val w.val z.val f.val
    p.source (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
    (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ z.isLt)
    (Nat.le_of_lt_succ f.isLt) (crop.symm.trans hentry)

#print axioms caps_phase52_incoming53_profile
#print axioms caps_phase53_five_fourth_lower
#print axioms caps_phase53_ten_fourth_upper
#print axioms caps_phase53_fifteen_fourth_lower
#print axioms caps_phase53_fifteen_excluded
#print axioms caps_phase52_incoming53_extended_profile
#print axioms caps_phase53_five_six_two_four_excluded
#print axioms caps_phase53_ten_eleven_one_excluded
end W20ScalarT240.Terminal53IncomingBounds
