import P196.W20ScalarT240.Terminal57TwoClosedAlgebra
import P196.W20ScalarT240.Terminal57TwoNineRangeActual

namespace W20ScalarT240.Terminal57TwoClosed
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

private theorem disjoint_thirds (z : Nat)
    (hlow : z∈[2,3,4]) (hhigh : z∈[11,12,16,17]) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hlow hhigh
  omega

/-- Both actual cut3 gates are derived at index3 through separate cut4 inlets. -/
theorem caps_phase57_two_ten_ports_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h57 : (rows.getD (base+57) []).take 3=[8,2,10])
    (hcut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=0)
    (hcut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 3=1)
    (hlater : (rows.getD (base+61) []).getD 2 0∈[11,12,16,17]) : False := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let x0 := (rows.getD (base+57) []).getD 3 0
  have p57raw : (rows.getD (base+57) []).take 4=[8,2,10,x0] := by
    calc
      _ = (rows.getD (base+57) []).take 3 ++ [x0] :=
        take_succ_getD _ 3 (by
          rw [ports57.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [8,2,10,x0] := congrArg (fun q : List Nat => q ++ [x0]) h57
  have xb : x0≤18 := ports57.2.2.1 x0
    (List.mem_of_mem_take (by rw [p57raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have p57 : (rows.getD (base+57) []).take 4=[8,2,10,x.val] := p57raw
  obtain ⟨a,acut,e57⟩ := actual_forward width rows hc base hb
    57 (by decide) 4 (by decide) hw4 4 (by decide)
  have p58 : (rows.getD (base+58) []).take 4=row58 x a := by
    change (rows.getD (base+58) []).take 4=
      (step 57 ((rows.getD (base+57) []).take 4) a.val).take 4 at e57
    simpa only [p57,row58] using e57
  obtain ⟨b,bcut,e58⟩ := actual_forward width rows hc base hb
    58 (by decide) 4 (by decide) hw4 4 (by decide)
  have p59 : (rows.getD (base+59) []).take 4=row59 x a b := by
    change (rows.getD (base+59) []).take 4=
      (step 58 ((rows.getD (base+58) []).take 4) b.val).take 4 at e58
    simpa only [p58,row59] using e58
  obtain ⟨c,ccut,e59⟩ := actual_forward width rows hc base hb
    59 (by decide) 4 (by decide) hw4 4 (by decide)
  have p60 : (rows.getD (base+60) []).take 4=row60 x a b c := by
    change (rows.getD (base+60) []).take 4=
      (step 59 ((rows.getD (base+59) []).take 4) c.val).take 4 at e59
    simpa only [p59,row60] using e59
  obtain ⟨d,dcut,e60⟩ := actual_forward width rows hc base hb
    60 (by decide) 4 (by decide) hw4 3 (by decide)
  have p61 : (rows.getD (base+61) []).take 3=row61 x a b c d := by
    change (rows.getD (base+61) []).take 3=
      (step 60 ((rows.getD (base+60) []).take 4) d.val).take 3 at e60
    simpa only [p60,row61] using e60
  have cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=
      (x.val+a.val)/10 :=
    actual_cut3 width rows hc _ (phase_lt base 57 hb (by decide))
      hw4 [8,2,10,x.val] p57 a acut
  have cut59 := actual_cut3 width rows hc _ (phase_lt base 59 hb (by decide))
    hw4 (row59 x a b) p59 c ccut
  have h0 : (x.val+a.val)/10=0 := cut57.symm.trans hcut57
  have h1 : ((row59 x a b).getD 3 0+c.val)/10=1 := cut59.symm.trans hcut59
  have low : (rows.getD (base+61) []).getD 2 0∈[2,3,4] := by
    rw [take_value _ _ 3 2 (by decide) p61]
    exact certificate x a b c d h0 h1
  exact disjoint_thirds _ low hlater

theorem caps_phase57_two_new_range_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+57) []).take 2=[8,2])
    (hthird : (rows.getD (base+57) []).getD 2 0∈[9,10,11,12,13,14,15,16,17]) :
    False := by
  have p := Terminal57TwoNineRange.caps_phase57_two_new_range_profile
    width rows hc base hb hpair hthird
  exact caps_phase57_two_ten_ports_excluded width rows hc base hb
    p.prefix57 p.carry57_three_zero p.carry59_three_one p.third61_values

#print axioms caps_phase57_two_ten_ports_excluded
#print axioms caps_phase57_two_new_range_excluded
end W20ScalarT240.Terminal57TwoClosed
