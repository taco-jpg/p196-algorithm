import P196.W20ScalarT240.Terminal53FifteenReturnAlgebra
import P196.W20ScalarT240.OuterThird53Ports
import P196.W20ScalarT240.Terminal57TwoClosedActual
import P196.W20ScalarT240.Terminal57NineThirdActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal53FifteenReturn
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

private theorem seven_to_ten (v : Nat) (hlo : 7≤v) (hhi : v≤9) :
    v∈[7,8,9,10] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem caps_phase57_nine_third_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+57) []).take 2=[8,9]) :
    (rows.getD (base+57) []).getD 2 0≤9 := by
  have hw : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  have ports := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let value := (rows.getD (base+57) []).getD 2 0
  have raw57 : (rows.getD (base+57) []).take 3=[8,9,value] := by
    calc
      _ = (rows.getD (base+57) []).take 2 ++ [value] :=
        take_succ_getD _ 2 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 2<3) hw)
      _ = [8,9,value] := congrArg (fun q : List Nat => q ++ [value]) hpair
  have bound : value≤18 := ports.2.2.1 value
    (List.mem_of_mem_take (by rw [raw57]; simp))
  let z : Fin 19 := ⟨value,Nat.lt_succ_of_le bound⟩
  have q57 : (rows.getD (base+57) []).take 3=[8,9,z.val] := raw57
  obtain ⟨e,ecut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 3 (by decide) hw 3 (by decide)
  have q58 : (rows.getD (base+58) []).take 3=
      (step 57 [8,9,z.val] e.val).take 3 := by
    change (rows.getD (base+58) []).take 3=
      (step 57 ((rows.getD (base+57) []).take 3) e.val).take 3 at out57
    simpa only [q57] using out57
  have domain : headDomain (base+58)=[16] := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head := caps_head_domain width rows hc (base+58)
    (phase_lt base 58 hb (by decide))
  rw [domain] at head
  have actualHead : (rows.getD (base+58) []).getD 0 0=16 := by
    simpa only [headDigit,List.mem_singleton] using head
  have croppedHead : ((step 57 [8,9,z.val] e.val).take 3).getD 0 0=16 :=
    (take_value _ _ 3 0 (by decide) q58).symm.trans actualHead
  have fullHead : (step 57 [8,9,z.val] e.val).getD 0 0=16 :=
    (take_value (step 57 [8,9,z.val] e.val) _ 3 0 (by decide) rfl).trans croppedHead
  exact nine_head_bound z e fullHead

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  xval : x.val=(rows.getD (base+53) []).getD 3 0
  acut : a.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4
  bcut : b.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4
  ccut : c.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4
  dcut : d.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4
  q53 : (rows.getD (base+53) []).take 4=[12,14,15,x.val]
  q54 : (rows.getD (base+54) []).take 4=row54 x a
  q55 : (rows.getD (base+55) []).take 4=row55 x a b
  q56 : (rows.getD (base+56) []).take 4=row56 x a b c
  q57 : (rows.getD (base+57) []).take 3=row57 x a b c d
  history : OuterThird53Ports.CarryHistory 15
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3)
  scalar : Profile x a b c d
  cut53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=0
  cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=0
  cut55four : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0
  cut56 : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3=1
  fixed55 : (rows.getD (base+55) []).take 4=[7,6,3,5]
  fixed56 : (rows.getD (base+56) []).take 4=[14,12,6,10]
  fixed57 : (rows.getD (base+57) []).take 3=[8,9,7]

theorem caps_phase53_fifteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,14,15]) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base x a b c d := by
  have hw : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have ports := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
  let value := (rows.getD (base+53) []).getD 3 0
  have raw53 : (rows.getD (base+53) []).take 4=[12,14,15,value] := by
    calc
      _ = (rows.getD (base+53) []).take 3 ++ [value] :=
        take_succ_getD _ 3 (by
          rw [ports.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw)
      _ = [12,14,15,value] := congrArg (fun q : List Nat => q ++ [value]) hentry
  have bound : value≤18 := ports.2.2.1 value
    (List.mem_of_mem_take (by rw [raw53]; simp))
  let x : Fin 19 := ⟨value,Nat.lt_succ_of_le bound⟩
  have p53 : (rows.getD (base+53) []).take 4=[12,14,15,x.val] := raw53
  obtain ⟨a,acut,e53⟩ := actual_forward width rows hc base hb
    53 (by decide) 4 (by decide) hw 4 (by decide)
  have p54 : (rows.getD (base+54) []).take 4=row54 x a := by
    change (rows.getD (base+54) []).take 4=
      (step 53 ((rows.getD (base+53) []).take 4) a.val).take 4 at e53
    simpa only [p53,row54] using e53
  obtain ⟨b,bcut,e54⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide) hw 4 (by decide)
  have p55 : (rows.getD (base+55) []).take 4=row55 x a b := by
    change (rows.getD (base+55) []).take 4=
      (step 54 ((rows.getD (base+54) []).take 4) b.val).take 4 at e54
    simpa only [p54,row55] using e54
  obtain ⟨c,ccut,e55⟩ := actual_forward width rows hc base hb
    55 (by decide) 4 (by decide) hw 4 (by decide)
  have p56 : (rows.getD (base+56) []).take 4=row56 x a b c := by
    change (rows.getD (base+56) []).take 4=
      (step 55 ((rows.getD (base+55) []).take 4) c.val).take 4 at e55
    simpa only [p55,row56] using e55
  obtain ⟨d,dcut,e56⟩ := actual_forward width rows hc base hb
    56 (by decide) 4 (by decide) hw 3 (by decide)
  have p57 : (rows.getD (base+57) []).take 3=row57 x a b c d := by
    change (rows.getD (base+57) []).take 3=
      (step 56 ((rows.getD (base+56) []).take 4) d.val).take 3 at e56
    simpa only [p56,row57] using e56
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, base=80*k.val := by
    rcases hb with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have time53 : 53+80*k.val=base+53 := by
    simpa only [hk] using Nat.add_comm 53 (80*k.val)
  have time55 : 55+80*k.val=base+55 := by
    simpa only [hk] using Nat.add_comm 55 (80*k.val)
  have time56 : 56+80*k.val=base+56 := by
    simpa only [hk] using Nat.add_comm 56 (80*k.val)
  have history := OuterThird53Ports.caps_high_port_history width rows
    (Nat.le_trans (by decide : 3≤4) hw) hc k
  rw [time53,time55,time56] at history
  change OuterThird53Ports.CarryHistory ((rows.getD (base+53) []).getD 2 0)
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3) at history
  have third53 : (rows.getD (base+53) []).getD 2 0=15 :=
    take_value _ _ 3 2 (by decide) hentry
  rw [third53] at history
  have link53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=
      (x.val+a.val)/10 :=
    actual_cut3 width rows hc _ (phase_lt base 53 hb (by decide)) hw _ p53 a acut
  have link55 := actual_cut3 width rows hc _
    (phase_lt base 55 hb (by decide)) hw _ p55 c ccut
  have link56 := actual_cut3 width rows hc _
    (phase_lt base 56 hb (by decide)) hw _ p56 d dcut
  have nested := history
  rw [link53,link55,link56] at nested
  have checked := certificate x a b c d nested
  have value57 : (rows.getD (base+57) []).getD 2 0=
      (row57 x a b c d).getD 2 0 :=
    take_value _ _ 3 2 (by decide) p57
  have pair57 : (rows.getD (base+57) []).take 2=(row57 x a b c d).take 2 := by
    simpa only [List.take_take] using congrArg (List.take 2) p57
  have seven : (rows.getD (base+57) []).getD 2 0=7 := by
    rcases checked.1 with two | nine
    · have actualPair : (rows.getD (base+57) []).take 2=[8,2] :=
        pair57.trans two.1
      have actualThird : (rows.getD (base+57) []).getD 2 0∈
          [9,10,11,12,13,14,15,16,17] := by
        rw [value57]
        exact two.2
      exact False.elim (Terminal57TwoClosed.caps_phase57_two_new_range_excluded
        width rows hc base hb actualPair actualThird)
    · have actualPair : (rows.getD (base+57) []).take 2=[8,9] :=
        pair57.trans nine.2.1
      have lower : 7≤(rows.getD (base+57) []).getD 2 0 := by
        rw [value57]
        exact nine.2.2
      have upper := caps_phase57_nine_third_upper width rows hc base hb actualPair
      exact Terminal57NineThird.caps_phase57_nine_third_seven
        width rows hc base hb actualPair (seven_to_ten _ lower upper)
  have selected := checked.2 (value57.symm.trans seven)
  have fields := selected
  rcases fields with ⟨sel,zero,c0,f55,f56,f57,last⟩
  have cut53zero : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=0 :=
    link53.trans zero
  have relation : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3 ∧
      (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=1 →
        highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3=0) := by
    simpa [OuterThird53Ports.CarryHistory] using history
  exact ⟨x,a,b,c,d,{
    xval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q53 := p53
    q54 := p54
    q55 := p55
    q56 := p56
    q57 := p57
    history := history
    scalar := selected
    cut53 := cut53zero
    cut55 := relation.1.trans cut53zero
    cut55four := ccut.symm.trans c0
    cut56 := link56.trans last
    fixed55 := p55.trans f55
    fixed56 := p56.trans f56
    fixed57 := p57.trans f57
  }⟩

theorem caps_phase53_fifteen_selected
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+53) []).take 3=[12,14,15]) :
    (((rows.getD (base+53) []).getD 3 0=1 ∧
        highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=0) ∨
      ((rows.getD (base+53) []).getD 3 0=5 ∧
        highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1)) ∧
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3=0 ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3=0 ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0 ∧
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3=1 ∧
    (rows.getD (base+55) []).take 4=[7,6,3,5] ∧
    (rows.getD (base+56) []).take 4=[14,12,6,10] ∧
    (rows.getD (base+57) []).take 3=[8,9,7] := by
  obtain ⟨x,a,b,c,d,p⟩ :=
    caps_phase53_fifteen_profile width rows hc base hb hentry
  have selected :
      (((rows.getD (base+53) []).getD 3 0=1 ∧
          highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=0) ∨
        ((rows.getD (base+53) []).getD 3 0=5 ∧
          highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1)) := by
    rcases p.scalar.1 with ⟨hx,ha⟩ | ⟨hx,ha⟩
    · exact Or.inl ⟨p.xval.symm.trans hx,p.acut.symm.trans ha⟩
    · exact Or.inr ⟨p.xval.symm.trans hx,p.acut.symm.trans ha⟩
  exact ⟨selected,p.cut53,p.cut55,p.cut55four,p.cut56,p.fixed55,p.fixed56,p.fixed57⟩

#print axioms caps_phase57_nine_third_upper
#print axioms caps_phase53_fifteen_profile
#print axioms caps_phase53_fifteen_selected
end W20ScalarT240.Terminal53FifteenReturn
