import P196.W20ScalarT240.Terminal57TwoFullClosedAlgebra
import P196.W20ScalarT240.Terminal57TwoClosedActual
import P196.W20ScalarT240.Terminal57SevenClosedActual

namespace W20ScalarT240.Terminal57TwoFullClosed
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal57TwoNineRange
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

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  future : Terminal57SixtyFive.Actual61Profile rows base
  xval : x.val=(rows.getD (base+57) []).getD 2 0
  acut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3
  bcut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 3
  ccut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 3
  dcut : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 3
  q57 : (rows.getD (base+57) []).take 3=[8,2,x.val]
  q58 : (rows.getD (base+58) []).take 3=row58 2 x a
  q59 : (rows.getD (base+59) []).take 3=row59 2 x a b
  q60 : (rows.getD (base+60) []).take 3=row60 2 x a b c
  q61 : (rows.getD (base+61) []).take 2=row61 2 x a b c d
  cut57_two : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 2=1
  cut59_two : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 2=0
  range : x.val∈[9,10,11,12,13,14,15,16,17]

/-- All third57 values start in Fin19. Exact heads, not an assumed
third-domain premise, supply the accepted restricted-range caller. -/
theorem caps_phase57_two_full_range_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+57) []).take 2=[8,2]) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base x a b c d := by
  have hw5 := caps_width_five width rows hc
  have hw : 3≤width := Nat.le_trans (by decide) hw5
  have ports := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (phase_lt base 57 hb (by decide)))
  let value := (rows.getD (base+57) []).getD 2 0
  have q57raw : (rows.getD (base+57) []).take 3=[8,2,value] := by
    calc
      _ = (rows.getD (base+57) []).take 2 ++ [value] :=
        take_succ_getD _ 2 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [8,2,value] := congrArg (fun q : List Nat => q ++ [value]) hpair
  have bound : value≤18 := ports.2.2.1 value
    (List.mem_of_mem_take (by rw [q57raw]; simp))
  let x : Fin 19 := ⟨value,Nat.lt_succ_of_le bound⟩
  have q57 : (rows.getD (base+57) []).take 3=[8,2,x.val] := q57raw
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 3 (by decide) hw 3 (by decide)
  have q58 : (rows.getD (base+58) []).take 3=row58 2 x a := by
    change (rows.getD (base+58) []).take 3=
      (step 57 ((rows.getD (base+57) []).take 3) a.val).take 3 at out57
    rw [q57] at out57
    exact out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 3 (by decide) hw 3 (by decide)
  have q59 : (rows.getD (base+59) []).take 3=row59 2 x a b := by
    change (rows.getD (base+59) []).take 3=
      (step 58 ((rows.getD (base+58) []).take 3) b.val).take 3 at out58
    rw [q58] at out58
    exact out58
  obtain ⟨c,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 3 (by decide) hw 3 (by decide)
  have q60 : (rows.getD (base+60) []).take 3=row60 2 x a b c := by
    change (rows.getD (base+60) []).take 3=
      (step 59 ((rows.getD (base+59) []).take 3) c.val).take 3 at out59
    rw [q59] at out59
    exact out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 3 (by decide) hw 2 (by decide)
  have q61 : (rows.getD (base+61) []).take 2=row61 2 x a b c d := by
    change (rows.getD (base+61) []).take 2=
      (step 60 ((rows.getD (base+60) []).take 3) d.val).take 2 at out60
    rw [q60] at out60
    exact out60
  have heads := actual_heads width rows hc base hb
  have value58 := take_value _ _ 3 0 (by decide) q58
  have value61 := take_value _ _ 2 0 (by decide) q61
  have h58 : (row58 2 x a).getD 0 0=16 := value58.symm.trans heads.1
  have h61 : (row61 2 x a b c d).getD 0 0=7 :=
    value61.symm.trans heads.2.2.2
  obtain ⟨gate57,gate59,selected⟩ := certificate x a b c d h58 h61
  have link57 := actual_cut2 width rows hc (base+57)
    (phase_lt base 57 hb (by decide)) hw _ q57 a acut
  have link59 := actual_cut2 width rows hc (base+59)
    (phase_lt base 59 hb (by decide)) hw _ q59 c ccut
  have cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 2=1 :=
    link57.trans gate57
  have cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 2=0 :=
    link59.trans gate59
  exact ⟨x,a,b,c,d,{
    future := Terminal57SixtyFive.caps_phase61_refined_profile width rows hc base hb,
    xval := rfl,
    acut := acut,
    bcut := bcut,
    ccut := ccut,
    dcut := dcut,
    q57 := q57,
    q58 := q58,
    q59 := q59,
    q60 := q60,
    q61 := q61,
    cut57_two := cut57,
    cut59_two := cut59,
    range := selected }⟩

theorem caps_phase57_two_pair_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+57) []).take 2=[8,2]) : False := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase57_two_full_range_profile width rows hc base hb hpair
  have range : (rows.getD (base+57) []).getD 2 0∈[9,10,11,12,13,14,15,16,17] := by
    rw [←p.xval]
    exact p.range
  exact Terminal57TwoClosed.caps_phase57_two_new_range_excluded
    width rows hc base hb hpair range

private theorem head57_facts (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    base+57<240 ∧ (base+57)%80≠45 ∧
    (leftRow (base+57)).getD (cut (base+57)%20) 0=8 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem pair_of_values (q : List Nat) (v : Nat) (hl : 2≤q.length)
    (h0 : q.getD 0 0=8) (h1 : q.getD 1 0=v) : q.take 2=[8,v] := by
  cases q with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      change x=8 at h0
      change y=v at h1
      change [x,y]=[8,v]
      rw [h0,h1]

private theorem actual_pair57
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (v : Nat) (hv : (rows.getD (base+57) []).getD 1 0=v) :
    (rows.getD (base+57) []).take 2=[8,v] := by
  have facts := head57_facts base hb
  have head := caps_head_bulk_except45 width rows hc (base+57) facts.1 facts.2.1
  have h0 : (rows.getD (base+57) []).getD 0 0=8 := head.trans facts.2.2
  have ports := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) facts.1)
  have hw := caps_width_five width rows hc
  have hl : 2≤(rows.getD (base+57) []).length := by
    rw [ports.1]
    exact Nat.le_trans (by decide) hw
  exact pair_of_values _ v hl h0 hv

theorem caps_phase57_second_ne_two
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+57) []).getD 1 0≠2 := by
  intro two
  exact caps_phase57_two_pair_excluded width rows hc base hb
    (actual_pair57 width rows hc base hb 2 two)

theorem caps_phase57_second_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+57) []).getD 1 0=9 := by
  rcases Terminal57SevenClosed.caps_phase57_second_two_or_nine
    width rows hc base hb with two | nine
  · exact False.elim (caps_phase57_second_ne_two width rows hc base hb two)
  · exact nine

theorem caps_phase57_nine_pair
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+57) []).take 2=[8,9] :=
  actual_pair57 width rows hc base hb 9
    (caps_phase57_second_nine width rows hc base hb)

#print axioms caps_phase57_two_full_range_profile
#print axioms caps_phase57_two_pair_excluded
#print axioms caps_phase57_second_ne_two
#print axioms caps_phase57_second_nine
#print axioms caps_phase57_nine_pair
end W20ScalarT240.Terminal57TwoFullClosed
